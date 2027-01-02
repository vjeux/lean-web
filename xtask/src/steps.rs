//! Checks made of other checks: each step runs even when one before it failed, and the end says how
//! long each took, how much memory its largest process had, and what failed.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result};
use serde::{Deserialize, Serialize};

use crate::cli::Verdict;
use crate::processes::{self, Largest, Took};
use crate::{lake, large, test_knowledge};

pub struct Steps {
    started: Instant,
    done: Vec<Step>,
    left_out: Vec<String>,
}

struct Step {
    name: String,
    time: Duration,
    largest: Option<Largest>,
    /// What all of its processes had together at the most, in MiB, and what somebody has said that it takes, if that is all that was known of it.
    together: u64,
    says: Option<u64>,
    /// How long processors worked for it, all of them together, and how many it had.
    busy: Option<Duration>,
    processors: Option<usize>,
    ended: Ended,
}

impl Step {
    /// How many processors it kept busy, and of how many that it was told: `12.3 of 32`.
    fn kept_busy(&self) -> String {
        let (Some(busy), Some(had)) = (self.busy, self.processors) else { return String::new() };
        format!("{:.1} of {had}", busy.as_secs_f64() / self.time.as_secs_f64().max(0.001))
    }
}

/// How a step ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ended {
    Passed,
    /// A search has found something that nobody knew, which was there before this commit.
    Found,
    /// It found something wrong.
    Failed,
    CouldNotRun,
}

impl Ended {
    /// Whether nothing is wrong with what it was asked about, and what comes after it can start.
    pub fn is_good(self) -> bool {
        matches!(self, Ended::Passed | Ended::Found)
    }
}

/// A step that a process of its own runs, beside others: a command that somebody can also run by hand.
pub struct Job {
    pub name: String,
    pub command: Command,
    /// The steps that have to pass before it starts, for it needs what they make. One that is not in the same run is not waited for.
    pub after: Vec<String>,
    /// Those that have to be over before it starts, however they end: one keeps something that this one would have to make again, or writes where this one reads.
    pub behind: Vec<String>,
    /// One that it looks at while that one runs: it starts beside it, and `word` tells it when that one is over. Until then nothing is kept free for it, and then it has the place of that one. When that one has
    /// failed, it cannot run.
    pub beside: Option<&'static str>,
    /// How many processors it can keep busy: more of them do not make it quicker.
    pub processors: usize,
    /// It does many things that need nothing of each other, as the cases of a suite, so that it is quicker with more processors as long as there is work for each.
    has_many: bool,
    /// It has work for the whole machine for long, so it takes what the others leave (`filling_up`).
    fills_up: bool,
    /// It looks for something new, and what it finds says nothing about this commit (`Ended::Found`).
    is_search: bool,
    /// How many seconds it takes, as the last time; for ever when nobody knows.
    own: f64,
    /// How many seconds go by from its beginning to the end of what comes after it.
    way: f64,
    /// Another one needs what it makes, or runs beside it.
    is_waited_for: bool,
    /// Whether it has run here before, so that what it takes is known and not only said.
    is_known: bool,
    pub memory: Memory,
}

/// The memory of a step with all processes that it starts, in MiB.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Memory {
    /// It takes no more than this, by what was measured.
    Takes(u64),
    /// It starts as much as fits in what it is told, and is not quicker with more than this.
    Fills(u64),
}

impl Job {
    pub fn new(name: &str, command: Command, after: &[&str], processors: usize, memory: Memory) -> Job {
        let (name, after) = (name.to_string(), after.iter().map(|name| name.to_string()).collect());
        let (behind, beside, has_many, fills_up, is_search) = (vec![], None, false, false, false);
        let (own, way) = (f64::INFINITY, f64::INFINITY);
        Job {
            name,
            command,
            after,
            behind,
            beside,
            processors,
            has_many,
            fills_up,
            is_search,
            own,
            way,
            is_waited_for: false,
            is_known: false,
            memory,
        }
    }

    /// The same by how it went the last time. One that does many things does the same ones each time: it gets enough processors to be over after `SOON`, and no more than half of them, if what it takes of the memory with so many is no more than a quarter of all, and it takes of that what it had. What another one does depends on
    /// what has changed, so it takes what somebody has said, or what it had when that was more.
    fn by_the_last_time(mut self, went: &Went, all: Share) -> Job {
        self.processors = self.processors.clamp(1, all.processors.max(1));
        // What it has of memory for each processor, with some air.
        let takes = |processors: usize| {
            let had = went.megabytes * processors.max(went.processors) as u64 / went.processors.max(1) as u64;
            had + had / 4
        };
        if let Some(busy) = went.busy.filter(|_| self.has_many) {
            let mut enough = ((busy / SOON).ceil() as usize).min(all.processors / 2);
            while enough > self.processors && takes(enough) > all.megabytes / 4 {
                enough -= 1;
            }
            self.processors = self.processors.max(enough);
        }
        // One that had fewer the last time is over sooner now.
        let quicker =
            if self.has_many { went.processors as f64 / self.processors.max(1) as f64 } else { 1.0 };
        self.own = went.seconds * quicker.min(1.0);
        self.way = self.own;
        self.is_known = true;
        let had = takes(self.processors);
        self.memory = match self.memory {
            Memory::Takes(_) if self.has_many && went.megabytes > 0 => Memory::Takes(had),
            Memory::Takes(said) => Memory::Takes(said.max(had)),
            // With more of them it is not done sooner when there is no memory for what it starts on them.
            Memory::Fills(said) if self.has_many => Memory::Fills(said.max(had.min(all.megabytes / 3))),
            Memory::Fills(said) => Memory::Fills(said),
        };
        self
    }

    /// The same behind another step.
    pub fn behind(mut self, step: &str) -> Job {
        self.behind.push(step.to_string());
        self
    }

    /// The same as one that does many things.
    pub fn of_many(self) -> Job {
        Job { has_many: true, ..self }
    }

    /// The same as one that has work for the whole machine for long, such as a suite with all of its slices. It is told that it may keep every processor busy, gets those that no other step wants, and none of the others waits for a processor that it has. Another one of these starts when the first ones leave some idle (`Load`).
    pub fn filling_up(self) -> Job {
        Job { fills_up: true, ..self }
    }

    /// What is not there for others while it runs with so much.
    fn keeps(&self, has: Share) -> Share {
        Share { processors: if self.fills_up { 0 } else { has.processors }, ..has }
    }

    /// The same as one that looks for something new.
    pub fn of_search(self) -> Job {
        Job { is_search: true, ..self }
    }

    /// The same beside another step.
    pub fn beside(self, step: &'static str) -> Job {
        Job { beside: Some(step), ..self }
    }
}

/// A job that is running.
struct Running {
    job: Job,
    has: Share,
    child: Child,
    started: Instant,
    largest: Option<Largest>,
    together: u64,
}

/// How many processors a step is told that it may keep busy, and how much memory is kept free for it.
#[derive(Clone, Copy, Debug, Default)]
pub struct Share {
    pub processors: usize,
    pub megabytes: u64,
}

/// How many times the processors that there are the steps that run beside each other may be told together. Most keep what they are told busy for a part of their time only. While each had its processors for itself, 80 of 174 worked on average, and steps of two minutes waited as long for a place (Jan 1 2027). The system
/// divides them better than any number that is said before, and gives less to who has less to go (`gives_way`). On a machine where the steps come one after the other it is 1.
pub const CROWD: usize = 3;

/// How much a step gives way to the others, as `nice` counts it, when the longest of those that run or wait has so many seconds to go: one with as many gives way to nobody, and one that is over long before gives way to all of them. One that others wait for gives way to nobody, however
/// long a suite is beside it: three that had never run here had 522 runners, and the build that five checks waited for took 895 s in place of 309 (Jan 1 2027). One that nobody knows and nobody waits for has the least claim.
/// And one that looks for something new has the same time each time, so that it is not over later with less, but has looked at less: in a minute 1,448 programs, where it has 30,931 with the machine for itself.
fn gives_way(job: &Job, longest: f64) -> u32 {
    let part = match job.is_waited_for || job.is_search {
        true => 1.0,
        false if job.way.is_finite() && longest > 0.0 => (job.way / longest).clamp(0.0, 1.0),
        false => 0.0,
    };
    ((1.0 - part) * f64::from(LEAST_CLAIM)).round() as u32
}

/// What one with no time at all would give way by. By the system's weights a program with 10 has a tenth of what one with 0 has where both want a processor, and all of it where nobody else does.
const LEAST_CLAIM: u32 = 10;

/// What one that fills up gives way by: with that it gets next to nothing of a processor that another step wants.
const LAST: u32 = 19;

/// So many of those that fill up what the others leave run beside each other whatever they have, those with the longest way first: a run that takes as long as everything else together has to begin at
/// once. With one alone `shaders/cts` kept every processor for itself, and AV1, whose longest run takes an hour and a half, had not begun after 16 minutes (Jan 1 2027).
const FILLING: usize = 2;

/// How many of the processors have nothing to do for as long as `IDLE` when one more than these starts: each keeps all processors busy until only its longest runs are left, and has the memory of many then. AV1's last 23 runs took twenty minutes, and with a second suite that waited for memory 90 of 160
/// processors had nothing to do (Jan 1 2027).
const A_PART_IS_IDLE: usize = 8;
const IDLE: Duration = Duration::from_millis(if cfg!(test) { 300 } else { 5_000 });

/// How long the processors had work lately, by all that the steps have started.
struct Load {
    /// When somebody looked last, and how long those that were there then had worked.
    last: (Instant, u64),
    /// Since when a part of them has nothing to do.
    idle: Option<Instant>,
}

impl Load {
    fn from(now: Instant) -> Load {
        Load { last: (now, 0), idle: None }
    }

    /// They had worked so long in all, in milliseconds. What has ended since the last look and was waited for by nobody is not in it, so that less work is seen than there was, and never more.
    fn is(&mut self, worked: u64, now: Instant, processors: usize) {
        let between = now.duration_since(self.last.0).as_millis() as f64;
        let busy = worked.saturating_sub(self.last.1) as f64 / between.max(1.0);
        self.last = (now, worked);
        let is_idle = busy < (processors - processors / A_PART_IS_IDLE) as f64;
        self.idle = self.idle.filter(|_| is_idle).or_else(|| is_idle.then_some(now));
    }

    fn has_room(&self, now: Instant) -> bool {
        self.idle.is_some_and(|since| now.duration_since(since) >= IDLE)
    }

    /// Something has started that may take it.
    fn starts_again(&mut self) {
        self.idle = None;
    }
}

/// The same command, as one that gives way.
fn giving_way(command: &Command, by: u32) -> Command {
    let mut nice = Command::new("nice");
    nice.args(["-n", &by.to_string()]).arg(command.get_program()).args(command.get_args());
    for (name, value) in command.get_envs() {
        match value {
            Some(value) => nice.env(name, value),
            None => nice.env_remove(name),
        };
    }
    if let Some(directory) = command.get_current_dir() {
        nice.current_dir(directory);
    }
    nice
}

impl Share {
    /// What a step begins with that finds so much free of all that there is; none when it has to wait for more.
    fn of(job: &Job, all: Share, free: Share) -> Option<Share> {
        let least = Share::least(job, all);
        let (Memory::Takes(most) | Memory::Fills(most)) = job.memory;
        let free = if job.fills_up { Share { processors: all.processors.max(1), ..free } } else { free };
        let has_enough = free.processors >= least.processors && free.megabytes >= least.megabytes;
        has_enough.then(|| Share {
            processors: job.processors.clamp(1, all.processors.max(1)).min(free.processors),
            megabytes: most.min(all.megabytes).min(free.megabytes),
        })
    }

    /// With how much it begins at the least.
    fn least(job: &Job, all: Share) -> Share {
        Share {
            processors: job.processors.clamp(1, all.processors.max(1)).div_ceil(ENOUGH),
            megabytes: match job.memory {
                // One that takes more than there is runs alone.
                Memory::Takes(megabytes) => megabytes.min(all.megabytes),
                Memory::Fills(megabytes) => megabytes.min(all.megabytes).div_ceil(ENOUGH as u64),
            },
        }
    }

    fn without(self, other: Share) -> Share {
        Share {
            processors: self.processors.saturating_sub(other.processors),
            megabytes: self.megabytes.saturating_sub(other.megabytes),
        }
    }

    fn with(self, other: Share) -> Share {
        Share { processors: self.processors + other.processors, megabytes: self.megabytes + other.megabytes }
    }

    /// What a step has that starts beside another one: no more of the memory than that one, whose place it takes later.
    fn beside(job: &Job, all: Share, other: Share) -> Share {
        let (Memory::Takes(megabytes) | Memory::Fills(megabytes)) = job.memory;
        let processors = job.processors.clamp(1, all.processors.max(1));
        Share { processors, megabytes: megabytes.min(other.megabytes) }
    }
}

/// A step that there is not enough for. What is free is kept for it, or small ones would take it again and again; but one that is over before there is enough, or that takes nothing of what it needs then, can pass. In a cycle the suite that asks for most of the memory kept nearly everything
/// else waiting for two minutes until the last modules of a build were done, which took 4 processors of 176 (Jan 1 2027).
struct Waits {
    /// In how many seconds there is enough for it, when those that run take as long as the last time; for ever when nobody knows.
    from: f64,
    /// What it leaves then for others.
    left: Share,
}

impl Waits {
    /// `running` has in how many seconds each of those that run is over, and what it has.
    fn until(job: &Job, all: Share, free: Share, mut running: Vec<(f64, Share)>) -> Waits {
        running.sort_by(|(one, _), (other, _)| one.total_cmp(other));
        let mut there = free;
        for (from, has) in running {
            there = there.with(has);
            if Share::of(job, all, there).is_some() {
                return Waits { from, left: there.without(job.keeps(Share::least(job, all))) };
            }
        }
        Waits { from: f64::INFINITY, left: Share::default() }
    }

    /// What another one may start with before it, of so much that is free: all of it when it is over before, and else no more than what is left for others then.
    fn lets_pass(&mut self, job: &Job, all: Share, free: Share) -> Option<Share> {
        if self.from.is_finite() && job.own <= self.from {
            return Share::of(job, all, free);
        }
        let both = Share {
            processors: free.processors.min(self.left.processors),
            megabytes: free.megabytes.min(self.left.megabytes),
        };
        let has = Share::of(job, all, both)?;
        self.left = self.left.without(job.keeps(has));
        Some(has)
    }
}

/// The least that a step begins with when it asks for more, as a part of what it asks for: with less it would take too long, and what is free is
/// kept until there is so much.
const ENOUGH: usize = 2;

/// What a step says that begins with one of these is said again at the end: what it goes without, and what is wrong and holds nobody up.
const SAID_AGAIN: [&str; 3] = ["without ", test_knowledge::NOT_NEEDED, large::TO_BE_MEASURED];

/// How often somebody looks whether a job is over, and how often how much memory the running ones have.
const LOOK: Duration = Duration::from_millis(20);
const LOOK_AT_MEMORY: Duration = Duration::from_millis(200);

impl Steps {
    pub fn start() -> Steps {
        Steps { started: Instant::now(), done: Vec::new(), left_out: Vec::new() }
    }

    /// Run one step. One that cannot run fails the whole as well.
    pub fn step(&mut self, name: &str, run: impl FnOnce() -> Result<Verdict>) -> Ended {
        println!("== {name}");
        let started = Instant::now();
        let (result, largest) = processes::watch(run);
        let ended = match result {
            Ok(Verdict::Pass) => Ended::Passed,
            Ok(Verdict::Fail) => Ended::Failed,
            Err(why) => {
                println!("{name}: could not run: {why:#}");
                Ended::CouldNotRun
            }
        };
        let time = started.elapsed();
        let name = name.to_string();
        let (together, says, busy, processors) = (0, None, None, None);
        self.done.push(Step { name, time, largest, together, says, busy, processors, ended });
        ended
    }

    /// What somebody does between two steps, as one of them: what has no name in the end takes time that nobody looks for. Of a landing of 370 s, 61 were over before the first of its jobs, and its steps said 17 of them (Jan 1 2027).
    pub fn between<T>(&mut self, name: &str, work: impl FnOnce() -> Result<T>) -> Result<T> {
        let mut made = None;
        let ended = self.step(name, || {
            made = Some(work()?);
            Ok(Verdict::Pass)
        });
        made.with_context(|| format!("{name}: {ended:?}"))
    }

    /// Run jobs side by side on so many processors and in so much memory: each as soon as what it comes after has passed, and as there are both for it. It is told how
    /// many processors it may keep busy, and all of them together no more than `crowd` times what there is; those with the longest way to go have the first claim to a processor. Together they never have more memory than there is. One that fills its memory is told how much that is. What one writes is shown when it is over, in one piece, so that nobody has to take lines apart; while
    /// it runs, that is in a file of `logs`. One that cannot run, for whatever reason, is a step that could not, and the others go on.
    pub fn at_once(&mut self, jobs: Vec<Job>, all: Share, crowd: usize, logs: &Path) -> Result<()> {
        std::fs::create_dir_all(logs).with_context(|| format!("creating {}", logs.display()))?;
        let names: Vec<String> = jobs.iter().map(|job| job.name.clone()).collect();
        let before = self.done.len();
        let times = logs.join(TIMES);
        let mut known = read_times(&times);
        let by_the_last_time = |job: Job| match known.get(&job.name) {
            Some(went) => job.by_the_last_time(went, all),
            None => job,
        };
        let mut waiting = longest_first(jobs.into_iter().map(by_the_last_time).collect());
        for name in &names {
            // One that is left from before would say of this step what is so of another one.
            let word = word(logs, name);
            if word.exists() {
                std::fs::remove_file(&word).with_context(|| format!("removing {}", word.display()))?;
            }
        }
        let needs = waiting.iter().flat_map(|job| job.after.iter().map(String::as_str).chain(job.beside));
        let needs: BTreeSet<String> = needs.map(str::to_string).collect();
        for job in &mut waiting {
            job.is_waited_for = needs.contains(&job.name);
            job.after.retain(|name| names.contains(name));
            job.behind.retain(|name| names.contains(name));
            if let Some(name) = job.beside.take_if(|name| !names.iter().any(|own| own == name)) {
                say(logs, name, Ended::Passed)?;
            }
        }
        let mut running: Vec<Running> = Vec::new();
        let mut looked_at = Instant::now();
        let mut load = Load::from(Instant::now());
        while !waiting.is_empty() || !running.is_empty() {
            let over = self.done.len();
            let mut left = Vec::new();
            // Whoever waits for more than is free keeps what is free from those behind it. One that runs beside another has nothing for itself as long as that one runs.
            let is_running = |name: &str| running.iter().any(|one| one.job.name == name);
            let has_its_own = |one: &&Running| !one.job.beside.is_some_and(is_running);
            let in_all = Share { processors: all.processors.max(1) * crowd, ..all };
            let kept = |one: &Running| one.job.keeps(one.has);
            let mut free =
                running.iter().filter(has_its_own).fold(in_all, |free, one| free.without(kept(one)));
            let to_go = running.iter().map(|one| one.job.way - one.started.elapsed().as_secs_f64());
            let longest = to_go
                .chain(waiting.iter().map(|job| job.way))
                .filter(|way| way.is_finite())
                .fold(0.0, f64::max);
            // When each of those is over that run now, by the last time, and what it has; and the first one that there is not enough for.
            let to_go = |one: &Running| (one.job.own - one.started.elapsed().as_secs_f64()).max(0.0);
            let mut ends: Vec<(f64, Share)> =
                running.iter().filter(has_its_own).map(|one| (to_go(one), kept(one))).collect();
            let mut first: Option<Waits> = None;
            for job in std::mem::take(&mut waiting) {
                let ended = |name: &str| {
                    self.done[before..].iter().find(|step| step.name == name).map(|step| step.ended)
                };
                let is_wrong = |need: &&str| ended(need).is_some_and(|ended| !ended.is_good());
                let needs = || job.after.iter().map(String::as_str);
                if let Some(need) = needs().chain(job.beside).find(is_wrong) {
                    let why = format!("it needs what `{need}` makes");
                    self.could_not_run(job.name, &why, logs)?;
                    continue;
                }
                let other = job.beside.and_then(|name| running.iter().find(|one| one.job.name == name));
                let other = other.map(|one| one.has);
                let to_wait_for = job.beside.filter(|_| other.is_none());
                let behind = job.behind.iter().map(String::as_str);
                if needs().chain(behind).chain(to_wait_for).any(|need| ended(need).is_none())
                    || job.fills_up
                        && running.iter().filter(|one| one.job.fills_up).count() >= FILLING
                        && !load.has_room(Instant::now())
                {
                    left.push(job);
                    continue;
                }
                // One that starts beside another one takes nothing that somebody waits for.
                let own = other.map(|other| Share::beside(&job, all, other)).or_else(|| match &mut first {
                    Some(first) => first.lets_pass(&job, all, free),
                    None => Share::of(&job, all, free),
                });
                let Some(has) = own else {
                    if first.is_none() {
                        first = Some(Waits::until(&job, all, free, ends.clone()));
                    }
                    left.push(job);
                    continue;
                };
                if job.fills_up {
                    load.starts_again();
                }
                let keeps = job.keeps(has);
                if other.is_none() {
                    ends.push((job.own, keeps));
                }
                let name = job.name.clone();
                match started(job, has, longest, logs) {
                    Ok(one) => running.push(one),
                    Err(why) => self.could_not_run(name, &format!("{why:#}"), logs)?,
                }
                if other.is_none() {
                    free = free.without(keeps);
                }
            }
            waiting = left;
            if running.is_empty() && !waiting.is_empty() && self.done.len() == over {
                let all = names_of(&waiting);
                for job in std::mem::take(&mut waiting) {
                    self.could_not_run(job.name, &format!("these wait for each other: {all}"), logs)?;
                }
            }
            std::thread::sleep(LOOK);
            if looked_at.elapsed() >= LOOK_AT_MEMORY {
                let pids: Vec<u32> = running.iter().map(|one| one.child.id()).collect();
                let taken = processes::taken_below(&pids);
                load.is(taken.iter().map(|own| own.worked).sum(), Instant::now(), all.processors);
                for (one, Took { largest, together, .. }) in running.iter_mut().zip(taken) {
                    let both = [one.largest.take(), largest].into_iter().flatten();
                    one.largest = both.max_by_key(|own| own.megabytes);
                    one.together = one.together.max(together);
                }
                looked_at = Instant::now();
            }
            for mut one in std::mem::take(&mut running) {
                // What the system has counted for those that are over is more by this one afterwards, and by nobody else: only here is anybody waited for.
                let before = processes::time_of_ended();
                match one.child.try_wait() {
                    Ok(None) => running.push(one),
                    Ok(Some(status)) => {
                        let busy = processes::time_of_ended().zip(before).map(|(now, before)| now - before);
                        self.is_over(one, status, busy, logs)?;
                    }
                    Err(why) => {
                        let why = format!("nobody knows how it ended: {why}");
                        self.could_not_run(one.job.name, &why, logs)?;
                    }
                }
            }
        }
        // As they were asked for, so that two runs can be compared line by line.
        self.done[before..].sort_by_key(|step| names.iter().position(|name| *name == step.name));
        for step in &self.done[before..] {
            let went = Went::of(step);
            // One that found something wrong may have stopped early, so it only says that one takes longer than was known. One that could not run says nothing.
            let says_more = || known.get(&step.name).is_none_or(|last| last.seconds < went.seconds);
            if step.ended.is_good() || step.ended == Ended::Failed && says_more() {
                known.insert(step.name.clone(), went);
            }
        }
        // It is only for the order of the next ones.
        let _ = serde_json::to_string(&known).map(|text| std::fs::write(&times, text));
        Ok(())
    }

    fn could_not_run(&mut self, name: String, why: &str, logs: &Path) -> Result<()> {
        println!("== {name}\n{name}: could not run: {why}");
        let ended = Ended::CouldNotRun;
        say(logs, &name, ended)?;
        let (time, largest, together, says) = (Duration::ZERO, None, 0, None);
        self.done.push(Step { name, time, largest, together, says, busy: None, processors: None, ended });
        Ok(())
    }

    /// Show what a job wrote, and how it ended: 0 for all is well, 1 for something wrong, and anything else for one that could not run.
    fn is_over(
        &mut self,
        one: Running,
        status: ExitStatus,
        busy: Option<Duration>,
        logs: &Path,
    ) -> Result<()> {
        let Running { job, has, started, largest, together, .. } = one;
        println!("== {}", job.name);
        let said = std::fs::read(log(logs, &job.name)).unwrap_or_default();
        let said = String::from_utf8_lossy(&said);
        print!("{said}");
        let ended = match status.code() {
            Some(0) => Ended::Passed,
            Some(1) if job.is_search => Ended::Found,
            Some(1) => Ended::Failed,
            _ => {
                println!("{}: could not run: {}", job.name, processes::ended(status));
                Ended::CouldNotRun
            }
        };
        let is_said_again = |line: &&str| SAID_AGAIN.iter().any(|start| line.starts_with(start));
        self.left_out.extend(said.lines().filter(is_said_again).map(str::to_string));
        let (name, time) = (job.name, started.elapsed());
        // What the last run had is kept free the next time, and nobody has to say another number for it.
        let says = (!job.is_known).then_some(has.megabytes);
        let processors = Some(has.processors);
        say(logs, &name, ended)?;
        self.done.push(Step { name, time, largest, together, says, busy, processors, ended });
        Ok(())
    }

    /// How the step of this name has ended, if it is over.
    pub fn ended(&self, name: &str) -> Option<Ended> {
        self.done.iter().find(|step| step.name == name).map(|step| step.ended)
    }

    /// Go without a step, and say why, now and at the end: it is no failure, and nobody should take it for a pass.
    pub fn go_without(&mut self, why: String) {
        println!("== {why}");
        self.left_out.push(why);
    }

    /// Say how it went: whether every step passed, and whether that took longer than it may. One that is only slow is no reason to hold back what
    /// it checked; whoever owns the check makes it faster (spec 002 FR10, spec 007 DEC-7).
    pub fn finish(self, what: &str, limit: Option<Duration>) -> Verdict {
        let total = self.started.elapsed();
        println!("== {what}");
        for step in &self.done {
            let largest = step.largest.as_ref().map_or(String::new(), Largest::to_string);
            let verdict = match step.ended {
                Ended::Passed => "ok    ",
                Ended::Found => "found ",
                Ended::Failed | Ended::CouldNotRun => "FAILED",
            };
            let together = if step.together == 0 { String::new() } else { format!("{} MB", step.together) };
            println!(
                "{verdict} {:>6.1} s  {:<32} {:>13} {together:>10}  {largest}",
                step.time.as_secs_f64(),
                step.name,
                step.kept_busy()
            );
        }
        for step in self.done.iter().filter(|step| step.says.is_some_and(|says| step.together > says)) {
            println!(
                "{} took {} MB, and {} MB were kept free for it: what a step takes is said in xtask/src/gates.rs",
                step.name,
                step.together,
                step.says.unwrap_or_default()
            );
        }
        for why in &self.left_out {
            println!("{why}");
        }
        let in_time = limit.is_none_or(|limit| total <= limit);
        let good = self.done.iter().all(|step| step.ended.is_good());
        println!(
            "{what}: {} in {:.1} s{}",
            if good { "passed" } else { "FAILED" },
            total.as_secs_f64(),
            match limit {
                Some(limit) if !in_time =>
                    format!(", PAST THE LIMIT of {} s, which is to be repaired first", limit.as_secs()),
                Some(limit) => format!(" (limit {} s)", limit.as_secs()),
                None => String::new(),
            }
        );
        Verdict::pass_if(good)
    }
}

/// How each step went the last time that it passed, beside what they wrote.
const TIMES: &str = "times.json";

/// How long a step took, how long processors worked for it, all of them together, how many it was told that it may keep busy, and the memory that it had with all that it started, in MiB.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
struct Went {
    seconds: f64,
    busy: Option<f64>,
    processors: usize,
    megabytes: u64,
}

/// After how many seconds a step that does many things is to be over, if it had its processors for itself.
const SOON: f64 = 40.0;

impl Went {
    fn of(step: &Step) -> Went {
        Went {
            seconds: step.time.as_secs_f64(),
            busy: step.busy.map(|busy| busy.as_secs_f64()),
            processors: step.processors.unwrap_or(1),
            megabytes: step.together,
        }
    }
}

fn read_times(path: &Path) -> BTreeMap<String, Went> {
    std::fs::read_to_string(path).ok().and_then(|text| serde_json::from_str(&text).ok()).unwrap_or_default()
}

/// The jobs in the order in which they are done soonest: first the one with which, and with what comes after it, most time goes by, as the last ones took. In the order in which somebody wrote them down a step of two minutes waited for a
/// minute and a half behind some of a second, for whoever waits for processors or memory keeps what is free from those behind it. One that nobody knows comes before the others, and of two alike the one that was asked for first.
fn longest_first(jobs: Vec<Job>) -> Vec<Job> {
    fn with_what_follows(job: &Job, jobs: &[Job], depth: usize) -> f64 {
        let follows = |other: &&Job| {
            let needs = other.after.iter().chain(&other.behind).map(String::as_str).chain(other.beside);
            depth > 0 && needs.into_iter().any(|name| name == job.name)
        };
        let after = jobs.iter().filter(follows).map(|other| with_what_follows(other, jobs, depth - 1));
        job.way + after.fold(0.0, f64::max)
    }
    let all: Vec<f64> =
        jobs.iter().map(|job| with_what_follows(job, &jobs, jobs.len().min(DEEPEST))).collect();
    let mut jobs: Vec<Job> = all.into_iter().zip(jobs).map(|(way, job)| Job { way, ..job }).collect();
    jobs.sort_by(|one, other| other.way.total_cmp(&one.way));
    jobs
}

/// How many steps can come one after the other, for the sum of their times: two that wait for each other have no end.
const DEEPEST: usize = 8;

fn names_of(jobs: &[Job]) -> String {
    jobs.iter().map(|job| job.name.as_str()).collect::<Vec<_>>().join(", ")
}

/// Where a job writes while it runs.
fn log(logs: &Path, name: &str) -> PathBuf {
    logs.join(format!("{}.txt", name.replace(|c: char| !c.is_ascii_alphanumeric(), "-")))
}

/// The file that says how a job has ended, for one that runs beside it (`Job::beside`): it is not there before.
pub fn word(logs: &Path, name: &str) -> PathBuf {
    log(logs, name).with_extension("ended")
}

/// Whether the job of such a file has passed; nothing while it runs.
pub fn has_passed(word: &Path) -> Option<bool> {
    std::fs::read_to_string(word).ok().map(|text| text == PASSED)
}

const PASSED: &str = "passed\n";

/// Write how a job has ended. Whoever reads it finds all of it or nothing.
fn say(logs: &Path, name: &str, ended: Ended) -> Result<()> {
    let word = word(logs, name);
    let text = if ended.is_good() { PASSED } else { "failed\n" };
    let new = word.with_extension("new");
    std::fs::write(&new, text)
        .and_then(|()| std::fs::rename(&new, &word))
        .with_context(|| format!("writing {}", word.display()))
}

fn started(mut job: Job, has: Share, longest: f64, logs: &Path) -> Result<Running> {
    let output = std::fs::File::create(log(logs, &job.name))
        .with_context(|| format!("writing in {}", logs.display()))?;
    let by = if job.fills_up { LAST } else { gives_way(&job, longest) };
    if by > 0 {
        job.command = giving_way(&job.command, by);
    }
    job.command.stdin(Stdio::null()).stdout(output.try_clone()?).stderr(output);
    // Whoever starts threads or programs goes by one of these: our own tools and what they start, cargo with its compilers, and Lean.
    for name in [processors::SHARE, "CARGO_BUILD_JOBS", "RUST_TEST_THREADS", lake::THREADS] {
        job.command.env(name, has.processors.to_string());
    }
    if let Memory::Fills(_) = job.memory {
        job.command.env(processes::MEMORY, has.megabytes.to_string());
    }
    // On a machine that is busy it can be over before this program goes on, so the clock starts first.
    let started = Instant::now();
    let child = job.command.spawn().with_context(|| format!("starting {}", job.name))?;
    Ok(Running { job, has, child, started, largest: None, together: 0 })
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    /// spec 007 FR1, spec 002 FR10, spec 003 FR6: a check with a step that failed or could not run fails, whatever its time, and the steps after it still run; one
    /// whose steps have all passed passes, also past its limit.
    #[test]
    fn steps_fail_late_and_together() {
        let run = |verdicts: Vec<Result<Verdict>>, limit: Option<Duration>| {
            let mut steps = Steps::start();
            let count = verdicts.len();
            for verdict in verdicts {
                steps.step("step", || verdict);
            }
            assert_eq!(steps.done.len(), count);
            steps.finish("check", limit)
        };
        let minute = Some(Duration::from_secs(60));
        assert_eq!(run(vec![Ok(Verdict::Pass), Ok(Verdict::Pass)], minute), Verdict::Pass);
        assert_eq!(run(vec![Ok(Verdict::Fail), Ok(Verdict::Pass)], minute), Verdict::Fail);
        assert_eq!(run(vec![Err(anyhow::anyhow!("no")), Ok(Verdict::Pass)], minute), Verdict::Fail);
        assert_eq!(run(vec![Ok(Verdict::Pass)], Some(Duration::ZERO)), Verdict::Pass);
        assert_eq!(run(vec![Ok(Verdict::Fail)], Some(Duration::ZERO)), Verdict::Fail);
        assert_eq!(run(vec![Ok(Verdict::Pass)], None), Verdict::Pass);
    }

    /// spec 004 FR10, spec 002 FR10, FR13: steps that are processes run side by side, but for one that needs what another one makes; each says how it ended, and
    /// one whose need has failed is not run and no pass. What a step goes without stands at the end again.
    #[test]
    fn steps_run_side_by_side() {
        let place = std::env::temp_dir().join(format!("lean-web-steps-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        // Each writes when it starts and when it ends.
        let job = |name: &str, script: &str, after: &[&'static str]| {
            let mut command = Command::new("sh");
            let script = format!("echo +{name} >> order; ({script}); e=$?; echo -{name} >> order; exit $e");
            command.args(["-c", &script]).current_dir(&place);
            Job::new(name, command, after, 1, Memory::Takes(1))
        };
        // Two that wait for each other's word end only when both run.
        let meet = |own: &str, other: &str| {
            format!(
                "touch {own}; n=0; while [ ! -e {other} ]; do sleep 0.01; n=$((n+1)); [ $n -lt 9000 ] || exit 7; done"
            )
        };
        let run = |jobs: Vec<Job>, processors: usize| {
            let _ = std::fs::remove_file(place.join("order"));
            // What the run before took would say which comes first.
            let _ = std::fs::remove_dir_all(place.join("logs"));
            let mut steps = Steps::start();
            let done = steps.at_once(jobs, Share { processors, megabytes: 1000 }, 1, &place.join("logs"));
            let ended: Vec<(String, Ended)> =
                steps.done.iter().map(|step| (step.name.clone(), step.ended)).collect();
            let order = std::fs::read_to_string(place.join("order")).unwrap_or_default();
            (done, ended, order.lines().map(str::to_string).collect::<Vec<_>>(), steps.left_out)
        };
        let (done, ended, order, left_out) = run(
            vec![
                job("d", "exit 2", &["a"]),
                job("a", &meet("x", "y"), &[]),
                job("b", &meet("y", "x"), &["never asked for"]),
                job("c", "echo well; echo without a text; exit 1", &["a", "b"]),
                job("e", "true", &["b", "c"]),
            ],
            9,
        );
        assert!(done.is_ok());
        let of = |name: &str, ended: Ended| (name.to_string(), ended);
        let expected = [
            of("d", Ended::CouldNotRun),
            of("a", Ended::Passed),
            of("b", Ended::Passed),
            of("c", Ended::Failed),
            of("e", Ended::CouldNotRun),
        ];
        assert_eq!(ended, expected);
        assert_eq!(left_out, ["without a text"]);
        let at = |line: &str| order.iter().position(|own| own == line);
        assert!(at("+c") > at("-a") && at("+c") > at("-b") && at("+d") > at("-a"), "{order:?}");
        assert_eq!(at("+e"), None);
        // With one processor one at a time, in the order that they have.
        let (_, _, order, _) = run(vec![job("a", "sleep 0.05", &[]), job("b", "true", &[])], 1);
        assert_eq!(order, ["+a", "-a", "+b", "-b"]);
        // Whatever keeps one from running is said, and none of the others waits for it: a need that was not run itself, a program that is not
        // there, and two that wait for each other.
        let nobody = Job::new("d", Command::new(place.join("nobody")), &[], 1, Memory::Takes(1));
        let all = vec![
            job("a", "true", &["b"]),
            job("b", "true", &["c"]),
            job("c", "exit 1", &[]),
            nobody,
            job("e", "true", &[]),
        ];
        let (_, ended, ..) = run(all, 9);
        let not = Ended::CouldNotRun;
        let expected =
            [of("a", not), of("b", not), of("c", Ended::Failed), of("d", not), of("e", Ended::Passed)];
        assert_eq!(ended, expected);
        let (_, ended, ..) =
            run(vec![job("a", "true", &["b"]), job("b", "true", &["a"]), job("c", "true", &[])], 9);
        assert_eq!(ended, [of("a", not), of("b", not), of("c", Ended::Passed)]);
        // What only has to be over before another starts may fail, and is not waited for where it is not asked for.
        let (_, ended, order, _) = run(
            vec![
                job("a", "true", &[]).behind("b"),
                job("b", "sleep 0.05; exit 1", &[]),
                job("c", "true", &[]).behind("z"),
            ],
            9,
        );
        assert_eq!(ended, [of("a", Ended::Passed), of("b", Ended::Failed), of("c", Ended::Passed)]);
        let at = |line: &str| order.iter().position(|own| own == line);
        assert!(at("+a") > at("-b") && at("+c") < at("-b"), "{order:?}");
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 004 FR10: the step with which, and with what comes after it, most time goes by starts first, as the last ones took; where nobody knows, the one that was asked for first. What passed says how long it took for the next time, and what
    /// failed doesn't.
    #[test]
    fn what_takes_longest_starts_first() {
        let job = |name: &str, after: &[&'static str]| {
            Job::new(name, Command::new("true"), after, 1, Memory::Takes(1))
        };
        let all = Share { processors: 9, megabytes: 9 };
        let names = |known: &[(&str, f64)], jobs: Vec<Job>| -> Vec<String> {
            let went = |seconds: f64| Went { seconds, busy: None, processors: 1, megabytes: 0 };
            let of = |job: Job| match known.iter().find(|(name, _)| *name == job.name) {
                Some((_, time)) => job.by_the_last_time(&went(*time), all),
                None => job,
            };
            longest_first(jobs.into_iter().map(of).collect()).into_iter().map(|job| job.name).collect()
        };
        let all =
            || vec![job("a", &[]), job("b", &[]), job("c", &["a"]), job("d", &[]).behind("c"), job("e", &[])];
        assert_eq!(names(&[], all()), ["a", "b", "c", "d", "e"]);
        // One after the other, `a`, `c` and `d` take 9 s, and nobody knows `e`.
        let known = [("a", 1.0), ("b", 8.0), ("c", 3.0), ("d", 5.0)];
        assert_eq!(names(&known, all()), ["e", "a", "b", "c", "d"]);
        assert_eq!(
            names(&[("a", 1.0), ("b", 10.0), ("c", 3.0), ("d", 5.0), ("e", 6.0)], all()),
            ["b", "a", "c", "e", "d"]
        );
        // One that runs beside another has to be there when that one starts.
        assert_eq!(
            names(
                &[("guest", 9.0), ("host", 2.0), ("x", 5.0)],
                vec![job("x", &[]), job("guest", &[]).beside("host"), job("host", &[])]
            ),
            ["host", "guest", "x"]
        );
        // Two that wait for each other are in some order.
        assert_eq!(names(&[("a", 1.0), ("b", 2.0)], vec![job("a", &["b"]), job("b", &["a"])]).len(), 2);

        let place = std::env::temp_dir().join(format!("lean-web-longest-{}", std::process::id()));
        let run = |name: &str, script: &str| {
            let mut command = Command::new("sh");
            command.args(["-c", script]);
            let jobs = vec![Job::new(name, command, &[], 1, Memory::Takes(1))];
            Steps::start().at_once(jobs, Share { processors: 1, megabytes: 9 }, 1, &place).unwrap();
            let times = read_times(&place.join(TIMES)).into_iter();
            times.map(|(name, went)| (name, went.seconds)).collect::<BTreeMap<String, f64>>()
        };
        assert!(run("a", "sleep 0.1")["a"] >= 0.1);
        assert!(run("a", "exit 1")["a"] >= 0.1);
        let both = run("b", "true");
        assert!(both["a"] >= 0.1 && both.contains_key("b"));
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 004 FR10: a step that does many things, each by itself, gets more processors when it had work for them the last time, as long as there is memory for what it starts on them. What one takes of the memory is never less than what somebody has said, nor than what it had.
    #[test]
    fn a_step_gets_processors_for_its_work() {
        let all = Share { processors: 174, megabytes: 100_000 };
        let job = |memory| Job::new("a", Command::new("true"), &[], 32, memory);
        let went = |busy| Went { seconds: 100.0, busy, processors: 32, megabytes: 1_000 };
        let next = |job: Job, went: Went| {
            let job = job.by_the_last_time(&went, all);
            (job.processors, job.memory)
        };
        let one = || job(Memory::Takes(1));
        assert_eq!(next(one(), went(Some(3_000.0))), (32, Memory::Takes(1_250)));
        assert_eq!(next(one().of_many(), went(Some(2_560.0))), (64, Memory::Takes(2_500)));
        assert_eq!(next(one().of_many(), went(Some(90_000.0))), (87, Memory::Takes(3_397)));
        assert_eq!(next(one().of_many(), went(Some(50.0))), (32, Memory::Takes(1_250)));
        assert_eq!(next(one().of_many(), went(None)), (32, Memory::Takes(1_250)));
        // What somebody has said stands for one that does something else each time.
        assert_eq!(next(job(Memory::Takes(4_000)), went(Some(50.0))), (32, Memory::Takes(4_000)));
        assert_eq!(next(job(Memory::Takes(4_000)).of_many(), went(Some(50.0))), (32, Memory::Takes(1_250)));
        assert_eq!(next(job(Memory::Fills(5_000)).of_many(), went(Some(50.0))), (32, Memory::Fills(5_000)));
        // One that fills what it gets has use for what it had for each processor, up to a third of all; one that takes all processors is as long as it is with these.
        let whole = |memory| Job::new("a", Command::new("true"), &[], usize::MAX, memory).of_many();
        assert_eq!(next(whole(Memory::Fills(500)), went(Some(50.0))), (174, Memory::Fills(6_796)));
        assert_eq!(
            next(whole(Memory::Fills(500)), Went { megabytes: 20_000, ..went(Some(50.0)) }),
            (174, Memory::Fills(33_333))
        );
        let way = whole(Memory::Fills(1)).by_the_last_time(&went(Some(50.0)), all).way;
        assert!((18.0..19.0).contains(&way), "{way}");
        // With twice as many it is over in half of the time; and one that does a single thing is as quick as it was.
        assert_eq!(one().of_many().by_the_last_time(&went(Some(2_560.0)), all).way, 50.0);
        assert_eq!(one().by_the_last_time(&went(Some(2_560.0)), all).way, 100.0);
        // With a quarter of all of the memory it has as many as fit in that, and never fewer than somebody has said.
        let heavy = |megabytes| Went { megabytes, ..went(Some(90_000.0)) };
        assert_eq!(next(one().of_many(), heavy(16_000)), (40, Memory::Takes(25_000)));
        assert_eq!(next(one().of_many(), heavy(40_000)), (32, Memory::Takes(50_000)));
    }

    /// spec 004 FR10: together the steps that run are told of more processors than there are, for most keep theirs busy for a part of their time only; and who has less to go than the longest gives way to others where they want the same processor.
    #[test]
    fn a_crowd_of_steps_has_the_longest_first() {
        let by = |way: f64, longest: f64, is_waited_for: bool| {
            let job = Job::new("x", Command::new("true"), &[], 1, Memory::Takes(1));
            gives_way(&Job { way, is_waited_for, ..job }, longest)
        };
        assert_eq!([by(100.0, 100.0, false), by(50.0, 100.0, false), by(1.0, 100.0, false)], [0, 5, 10]);
        // One that nobody knows, and all of them when nobody knows any; and one that others wait for.
        assert_eq!([by(f64::INFINITY, 100.0, false), by(f64::INFINITY, 0.0, false)], [10; 2]);
        assert_eq!([by(f64::INFINITY, 0.0, true), by(1.0, 100.0, true)], [0; 2]);
        // One that looks for something new for a minute has looked at less when it gives way, and is over no later.
        let search = Job::new("x", Command::new("true"), &[], 1, Memory::Takes(1)).of_search();
        assert_eq!(gives_way(&Job { way: 1.0, ..search }, 100.0), 0);
        let place = std::env::temp_dir().join(format!("lean-web-crowd-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        let went = |seconds| Went { seconds, busy: None, processors: 4, megabytes: 1 };
        let known: BTreeMap<String, Went> =
            [("long", 9.0), ("short", 0.9)].map(|(name, time)| (name.to_string(), went(time))).into();
        std::fs::write(place.join(TIMES), serde_json::to_string(&known).unwrap()).unwrap();
        // Each says what it is told, by how much it gives way, and something that only its own command was told; and both wait until the other one is there.
        let job = |name: &str, other: &str| {
            let mut command = Command::new("sh");
            let script = format!(
                "touch {name}.is; n=0; until [ -e {other}.is ]; do sleep 0.01; n=$((n+1)); [ $n -lt 9000 ] || exit 7; done; echo $LEAN_WEB_PROCESSORS $(nice) $OWN"
            );
            command.args(["-c", &script]).current_dir(&place).env("OWN", name);
            Job::new(name, command, &[], 4, Memory::Takes(1))
        };
        let mut steps = Steps::start();
        let all = Share { processors: 4, megabytes: 9 };
        steps.at_once(vec![job("short", "long"), job("long", "short")], all, 2, &place).unwrap();
        assert!(steps.done.iter().all(|step| step.ended == Ended::Passed));
        let said = |name: &str| std::fs::read_to_string(place.join(format!("{name}.txt"))).unwrap();
        let own: u32 =
            String::from_utf8_lossy(&Command::new("nice").output().unwrap().stdout).trim().parse().unwrap();
        assert_eq!(said("long"), format!("4 {own} long\n"));
        assert_eq!(said("short"), format!("4 {} short\n", (own + 9).min(19)));
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 004 FR10: a step can run beside another one that it looks at, also when that one has all processors, and is told when that one is over. Then it has the place of that one, and nobody else gets it. When
    /// that one fails, it is told as well, and one that has not started yet cannot run.
    #[test]
    fn a_step_runs_beside_another() {
        let place = std::env::temp_dir().join(format!("lean-web-beside-{}", std::process::id()));
        let logs = place.join("logs");
        std::fs::create_dir_all(&logs).unwrap();
        // A word that an earlier run has left.
        std::fs::write(word(&logs, "host"), PASSED).unwrap();
        let job = |name: &str, script: &str, processors: usize| {
            let mut command = Command::new("sh");
            let script = format!("echo +{name} $LEAN_WEB_PROCESSORS >> order; {script}");
            command.args(["-c", &script]).current_dir(&place);
            Job::new(name, command, &[], processors, Memory::Takes(1))
        };
        // The host goes on until its guest is there, and the guest until it is told that the host is over.
        let wait = |until: &str| {
            format!("n=0; until {until}; do sleep 0.01; n=$((n+1)); [ $n -lt 9000 ] || exit 7; done")
        };
        let host = |end: u32| {
            job("host", &format!("{}; echo -host >> order; exit {end}", wait("grep -q +guest order")), 2)
        };
        let guest = || {
            let script = "[ ! -e logs/host.ended ] || exit 8; ".to_string()
                + &wait("[ -e logs/host.ended ]")
                + "; sleep 0.1; echo -guest $(cat logs/host.ended) >> order";
            job("guest", &script, 9).beside("host")
        };
        let run = |jobs: Vec<Job>| {
            let _ = std::fs::remove_file(place.join("order"));
            let mut steps = Steps::start();
            steps.at_once(jobs, Share { processors: 2, megabytes: 1000 }, 1, &logs).unwrap();
            let ended: Vec<Ended> = steps.done.iter().map(|step| step.ended).collect();
            let order = std::fs::read_to_string(place.join("order")).unwrap_or_default();
            (ended, order.lines().map(str::to_string).collect::<Vec<_>>())
        };
        let (ended, order) = run(vec![host(0), guest(), job("other", "true", 1)]);
        assert_eq!(ended, [Ended::Passed; 3]);
        // Which of two writes first that start together, nobody knows.
        assert_eq!(
            BTreeSet::from_iter(order[..2].iter().map(String::as_str)),
            ["+host 2", "+guest 2"].into()
        );
        assert_eq!(order[2..], ["-host", "-guest passed", "+other 1"]);
        let (ended, order) = run(vec![host(1), guest()]);
        assert_eq!((ended[0], order[3].as_str()), (Ended::Failed, "-guest failed"));
        // One whose host is not asked for finds that there is nothing to wait for; one whose host could not start does not start either.
        let (ended, order) = run(vec![job("guest", "cat logs/host.ended >> order", 1).beside("host")]);
        assert_eq!((ended, order), (vec![Ended::Passed], vec!["+guest 1".to_string(), "passed".to_string()]));
        let nobody = Job::new("host", Command::new(place.join("nobody")), &[], 1, Memory::Takes(1));
        assert_eq!(run(vec![nobody, guest()]), (vec![Ended::CouldNotRun; 2], vec![]));
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 004 FR10: together the steps that run never have more processors than there are, each is told how many it has, and no more than it can
    /// use; one that begins with less has at least half of that; and one that waits for many is not kept waiting by small ones behind it.
    #[test]
    fn steps_share_the_processors() {
        let place = std::env::temp_dir().join(format!("lean-web-shares-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        let job = |name: &str, time: &str, processors: usize| {
            let mut command = Command::new("sh");
            let own = "$LEAN_WEB_PROCESSORS $CARGO_BUILD_JOBS $RUST_TEST_THREADS $LEAN_NUM_THREADS";
            let script =
                format!("echo \"+ {name} {own}\" >> order; sleep {time}; echo \"- {name} {own}\" >> order");
            command.args(["-c", &script]).current_dir(&place);
            Job::new(name, command, &[], processors, Memory::Takes(1))
        };
        let mut jobs = vec![job("first", "0.3", 5), job("most", "0.1", 9), job("all", "0.1", usize::MAX)];
        jobs.extend((0..9).map(|i| job(&format!("small{i}"), "0.05", 1 + i % 4)));
        let wants: Vec<(String, usize)> =
            jobs.iter().map(|job| (job.name.clone(), job.processors.min(10))).collect();
        let mut steps = Steps::start();
        steps.at_once(jobs, Share { processors: 10, megabytes: 1000 }, 1, &place.join("logs")).unwrap();
        assert!(steps.done.iter().all(|step| step.ended == Ended::Passed) && steps.done.len() == 12);
        let order = std::fs::read_to_string(place.join("order")).unwrap();
        std::fs::remove_dir_all(&place).unwrap();
        let mut running = 0;
        let mut started = Vec::new();
        for line in order.lines() {
            let [what, name, has @ ..] = &line.split(' ').collect::<Vec<_>>()[..] else { panic!("{line}") };
            let count: usize = has[0].parse().unwrap();
            assert!(has.iter().all(|other| other == &has[0]) && has.len() == 4, "{line}");
            let wants = wants.iter().find(|(own, _)| own == name).unwrap().1;
            assert!((wants.div_ceil(2)..=wants).contains(&count), "{line}, of {wants}");
            match *what {
                "+" => (running += count, started.push(name.to_string())).0,
                _ => running -= count,
            }
            assert!(running <= 10, "{running} at `{line}`:\n{order}");
        }
        // The three large ones do not wait for the small ones that stand behind them.
        assert!(started[..3].iter().all(|name| !name.starts_with("small")), "{order}");
    }

    /// spec 003 FR6, spec 004 FR10: together the steps that run never have more memory than there is. One that fills what it gets is told how much that is, and begins with
    /// half of what it asks for at the least; one that takes more than there is runs alone.
    #[test]
    fn steps_share_the_memory() {
        let place = std::env::temp_dir().join(format!("lean-web-memory-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        let job = |name: &str, memory: Memory| {
            let mut command = Command::new("sh");
            let own = match memory {
                Memory::Takes(megabytes) => megabytes.to_string(),
                Memory::Fills(_) => "$LEAN_WEB_MEMORY".to_string(),
            };
            let script =
                format!("echo \"+ {name} {own}\" >> order; sleep 0.1; echo \"- {name} {own}\" >> order");
            command.args(["-c", &script]).current_dir(&place);
            Job::new(name, command, &[], 1, memory)
        };
        let jobs = vec![
            job("a", Memory::Takes(300)),
            job("fills", Memory::Fills(900)),
            job("b", Memory::Takes(400)),
            job("more", Memory::Takes(5000)),
            job("c", Memory::Takes(600)),
        ];
        let mut steps = Steps::start();
        steps.at_once(jobs, Share { processors: 9, megabytes: 1000 }, 1, &place.join("logs")).unwrap();
        assert!(steps.done.iter().all(|step| step.ended == Ended::Passed) && steps.done.len() == 5);
        let order = std::fs::read_to_string(place.join("order")).unwrap();
        std::fs::remove_dir_all(&place).unwrap();
        let mut running: Vec<(&str, u64)> = Vec::new();
        for line in order.lines() {
            let [what, name, has] = line.split(' ').collect::<Vec<_>>()[..] else { panic!("{line}") };
            if what == "+" {
                running.push((name, has.parse().unwrap()))
            } else {
                running.retain(|own| own.0 != name)
            }
            let taken: u64 = running.iter().map(|own| own.1).sum();
            assert!(taken <= 1000 || running.len() == 1, "{running:?}\n{order}");
        }
        // It had what the first one left.
        assert!(order.contains("+ fills 700\n"), "{order}");
        let of = |memory, free| {
            let all = Share { processors: 9, megabytes: 1000 };
            Share::of(&job("x", memory), all, Share { megabytes: free, ..all }).map(|own| own.megabytes)
        };
        assert_eq!([449, 450, 950].map(|free| of(Memory::Fills(900), free)), [None, Some(450), Some(900)]);
        assert_eq!([299, 300].map(|free| of(Memory::Takes(300), free)), [None, Some(300)]);
        assert_eq!([999, 1000].map(|free| of(Memory::Takes(5000), free)), [None, Some(1000)]);
    }

    /// spec 004 FR10: a step that there is not enough memory for does not keep others waiting for it that are over before there is enough, or that leave it what it needs then; and nobody starts for whom it would have to wait longer.
    #[test]
    fn a_step_that_waits_lets_others_pass() {
        let all = Share { processors: 9, megabytes: 1_000 };
        let job =
            |own: f64, memory: Memory| Job { own, ..Job::new("x", Command::new("true"), &[], 1, memory) };
        let of = |own: f64, megabytes: u64| job(own, Memory::Takes(megabytes));
        let has = |megabytes: u64| Share { processors: 1, megabytes };
        // 200 of 1,000 are free. In 5 s there are 400, and in 10 s enough for one of 700, which leaves 300.
        let waits = |running: [f64; 2]| {
            let running = running.into_iter().zip([200, 600]).map(|(to_go, own)| (to_go, has(own))).collect();
            Waits::until(&of(9.0, 700), all, Share { megabytes: 200, ..all }, running)
        };
        let mut known = waits([5.0, 10.0]);
        assert_eq!((known.from, known.left.megabytes), (10.0, 300));
        let free = Share { megabytes: 600, ..all };
        let mut passes = |job: &Job| known.lets_pass(job, all, free).map(|own| own.megabytes);
        // Over before, whatever it takes. What goes on behind it has to fit beside it, each with those that have passed already.
        assert_eq!((passes(&of(10.0, 600)), passes(&of(11.0, 301))), (Some(600), None));
        assert_eq!((passes(&of(11.0, 100)), passes(&of(f64::INFINITY, 201))), (Some(100), None));
        // One that fills what it gets has what is left.
        assert_eq!(passes(&job(99.0, Memory::Fills(300))), Some(200));
        assert_eq!(passes(&of(99.0, 1)), None);
        // Where nobody knows how long the others take, nobody is over before.
        let mut unknown = waits([f64::INFINITY; 2]);
        let mut passes = |job: &Job| unknown.lets_pass(job, all, free).map(|own| own.megabytes);
        assert_eq!(
            (passes(&of(1.0, 301)), passes(&of(1.0, 300)), passes(&of(1.0, 1))),
            (None, Some(300), None)
        );

        // The first one goes on until the small one is there, for which there is room only beside both.
        let place = std::env::temp_dir().join(format!("lean-web-pass-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        let job = |name: &str, script: &str, megabytes: u64| {
            let mut command = Command::new("sh");
            command.args(["-c", script]).current_dir(&place);
            Job::new(name, command, &[], 1, Memory::Takes(megabytes))
        };
        let waits = until("-e small");
        let waits = waits.as_str();
        let jobs =
            vec![job("first", waits, 600), job("large", "true", 700), job("small", "touch small", 300)];
        let mut steps = Steps::start();
        steps.at_once(jobs, all, 1, &place.join("logs")).unwrap();
        assert!(steps.done.iter().all(|step| step.ended == Ended::Passed) && steps.done.len() == 3);
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 004 FR10, spec 007 FR4: another step that fills up starts when a part of the processors has had nothing to do for a while, and then again only after as long.
    #[test]
    fn one_more_fills_up_where_processors_are_idle() {
        let start = Instant::now();
        let at = |looks: u32| start + IDLE / 10 * looks;
        let mut load = Load::from(start);
        let (mut worked, mut looks) = (0, 0);
        // So many of 160 are busy between two looks, of which ten take as long as `IDLE`.
        let mut busy = |load: &mut Load, processors: u64, times: u32| {
            for _ in 0..times {
                looks += 1;
                worked += processors * (IDLE / 10).as_millis() as u64;
                load.is(worked, at(looks), 160);
            }
            load.has_room(at(looks))
        };
        assert!(!busy(&mut load, 160, 30) && !busy(&mut load, 141, 30));
        assert!(!busy(&mut load, 139, 10), "for less than that long");
        assert!(busy(&mut load, 90, 1));
        // A moment in which all are busy begins it again.
        assert!(!busy(&mut load, 160, 1) && !busy(&mut load, 23, 10) && busy(&mut load, 23, 1));
        load.starts_again();
        assert!(!busy(&mut load, 23, 10) && busy(&mut load, 23, 1));
    }

    /// spec 004 FR10, spec 007 FR4: a step that fills up what the others leave stands in nobody's way: nobody waits for a processor that it has, for it gives way to everybody, and it begins also where every processor is taken. Two begin at once, and a third one where these leave processors idle, as here.
    #[test]
    fn what_fills_up_stands_in_nobodys_way() {
        let place = std::env::temp_dir().join(format!("lean-web-filling-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        let job = |name: &str, until_then: &str, processors: usize| {
            let mut command = Command::new("sh");
            let script = format!(
                "echo {name} $(nice) $LEAN_WEB_PROCESSORS >> order; touch {name}.is; {until_then}; echo -{name} >> order"
            );
            command.args(["-c", &script]).current_dir(&place);
            Job::new(name, command, &[], processors, Memory::Takes(1))
        };
        // `all` takes every processor until two that fill up are there, and these wait for one behind `all` that wants all of them as well, and for a third one that fills up. So each has to begin while those run that it is not to wait for, or the whole ends with 7: no order of what they
        // write says more, and whether the third one begins before `all` is over hangs on how busy the machine is (it stopped a landing on Jan 2 2027).
        let jobs = vec![
            job("all", &until("-e one.is ] && [ -e two.is"), 4),
            job("one", &until("-e last.is ] && [ -e three.is"), usize::MAX).filling_up(),
            job("two", &until("-e last.is ] && [ -e three.is"), usize::MAX).filling_up(),
            job("three", "true", usize::MAX).filling_up(),
            job("last", "true", 4),
        ];
        let mut steps = Steps::start();
        let started = Instant::now();
        steps.at_once(jobs, Share { processors: 4, megabytes: 9 }, 1, &place.join("logs")).unwrap();
        assert!(steps.done.iter().all(|step| step.ended == Ended::Passed) && steps.done.len() == 5);
        // Where no clock can be wrong: it waits for as long as this, however long everything takes.
        assert!(started.elapsed() >= IDLE, "the third one has started at once");
        let order = std::fs::read_to_string(place.join("order")).unwrap();
        assert!(
            ["one", "two", "three"].iter().all(|own| order.contains(&format!("{own} 19 4\n"))),
            "{order}"
        );
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 004 FR10: a step that failed after longer than it took before says how long the next one goes on, and one that failed sooner says nothing.
    #[test]
    fn a_step_that_fails_late_says_how_long_it_takes() {
        let place = std::env::temp_dir().join(format!("lean-web-late-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        let known = BTreeMap::from([("slow", 0.01), ("quick", 100.0)].map(|(name, seconds)| {
            (name.to_string(), Went { seconds, busy: None, processors: 1, megabytes: 1 })
        }));
        std::fs::write(place.join(TIMES), serde_json::to_string(&known).unwrap()).unwrap();
        let fails = |name: &str| {
            let mut command = Command::new("sh");
            command.args(["-c", "sleep 0.05; exit 1"]);
            Job::new(name, command, &[], 1, Memory::Takes(1))
        };
        let jobs = vec![fails("slow"), fails("quick"), fails("new")];
        Steps::start().at_once(jobs, Share { processors: 9, megabytes: 9 }, 1, &place).unwrap();
        let now = read_times(&place.join(TIMES));
        assert!(now["slow"].seconds >= 0.05 && now["new"].seconds >= 0.05 && now["quick"].seconds == 100.0);
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// What a script of a test waits with until something is so.
    fn until(what: &str) -> String {
        format!("n=0; until [ {what} ]; do sleep 0.01; n=$((n+1)); [ $n -lt 9000 ] || exit 7; done")
    }

    /// spec 003 FR7, spec 002 FR13: what a check goes without does not fail it, and is not one of its steps.
    #[test]
    fn what_is_left_out_is_no_step() {
        let mut steps = Steps::start();
        steps.go_without("without a/b: x 1 is not fetched".to_string());
        assert_eq!((steps.done.len(), steps.left_out.len()), (0, 1));
        assert_eq!(steps.finish("check", None), Verdict::Pass);
    }
}
