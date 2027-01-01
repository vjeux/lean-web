//! Talking to the Lean runner, `lean-web-run --host <host> --batch` (spec 004 FR18): one JSON
//! request per line, one JSON answer per line. A runner that crashes, runs out of time or takes too
//! much memory is stopped, and the next request starts a new one.

use std::collections::BTreeMap;
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{Receiver, sync_channel};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result};
use processors::{Had, Received};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

/// The program to run, with the arguments that make it read requests.
#[derive(Clone, Debug)]
pub struct Program {
    pub path: PathBuf,
    pub args: Vec<String>,
}

impl Program {
    /// The program with its arguments, with room to recurse, and ending at its first panic. Lean's compiled code says a panic, such as
    /// a read outside of an array, only on its standard error, and goes on with a default value. The answer can be right by luck then,
    /// and nobody reads the line. With this variable it ends there by a signal, SIGABRT, and its case is a crash that shows the line.
    pub fn command(&self) -> Command {
        let mut command = Command::new(&self.path);
        command.args(&self.args).env("LEAN_ABORT_ON_PANIC", "1");
        with_room_to_recurse(&mut command);
        command
    }
}

/// What stops a run. The steps stop it from inside, at the same step on every machine; time and memory are
/// behind them, and stop it from outside. What it waits for a processor on a machine that is busy with other things is no part of its time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub steps: u64,
    pub time: Duration,
    /// Resident memory of the runner, in MiB. Checked where `/proc` exists.
    pub memory: u64,
}

#[derive(Clone, Debug, Serialize)]
pub struct Request {
    pub test: String,
    /// `strict`, `non-strict` or `module`.
    pub mode: &'static str,
    pub preludes: Vec<String>,
    pub steps: u64,
    /// `false` for an agent that cannot block, as the main one of a browser.
    #[serde(rename = "canBlock", skip_serializing_if = "Option::is_none")]
    pub can_block: Option<bool>,
    /// Only say whether it is a program, and run nothing.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub parse: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Answer {
    pub completion: Completion,
    /// The prelude the completion comes from; `None` for the test itself.
    #[serde(rename = "in")]
    pub in_: Option<String>,
    pub error: Option<Thrown>,
    pub printed: Vec<String>,
    /// How an asynchronous test said it ended.
    #[serde(rename = "async")]
    pub async_: Option<AsyncEnd>,
    pub steps: u64,
    /// How often the runner had to compute a state again, for something that it had let go of (spec 004 FR18). It costs
    /// time and changes no answer.
    pub recomputed: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Completion {
    Normal,
    Throw,
    ParseError,
    EarlyError,
    ResolutionError,
    OutOfSteps,
    Limit,
    AssertFailed,
    Unsupported,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Thrown {
    /// The name of the constructor of what was thrown.
    pub name: String,
    pub message: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AsyncEnd {
    Done,
    Failed,
}

/// How one request ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome<A = Answer> {
    Answer(A),
    /// No answer within the time limit.
    OutOfTime,
    /// The runner's memory, in MiB, went past the limit.
    OutOfMemory(u64),
    /// The runner ended, or wrote something that is not an answer.
    Broken(String),
}

impl<A> Outcome<A> {
    /// Whether a limit outside of the runner ended the run: with more of everything, it might say something else.
    pub fn is_cut_short(&self) -> bool {
        matches!(self, Outcome::OutOfTime | Outcome::OutOfMemory(_))
    }
}

/// How much stack a runner may use, in KiB: a text of millions of nested nodes fills what a thread has by default, and a stack
/// that is never used costs nothing but addresses (spec 015 FR17).
const STACK: u64 = 64 * 1024 * 1024;

/// Give a runner that is about to start the stack that a deep text needs. Its runtime reads this while it starts, so every way
/// of starting one says it (spec 004 FR18).
pub fn with_room_to_recurse(command: &mut Command) -> &mut Command {
    command.env("LEAN_STACK_SIZE_KB", STACK.to_string())
}

/// The memory that runs have together, in MiB. What one may take is many times what most of them do, so a place in here is for what is expected of a run. When all together have more than there is,
/// one gives way that has more than that, and can go again with a place for as much as it had: the one of which least is lost for what it leaves. (In the cycle of Jan 1 2027 the one that had most
/// began again after 5,050 s, and everything else had waited for its end.)
pub struct Room {
    megabytes: AtomicU64,
    seats: Mutex<BTreeMap<usize, Seat>>,
}

#[derive(Clone, Copy, Debug)]
struct Seat {
    expected: u64,
    has: u64,
    since: Instant,
}

/// A place in a room, until it is dropped.
pub struct Seated {
    room: Arc<Room>,
    number: usize,
}

impl Room {
    pub fn new(megabytes: u64) -> Arc<Room> {
        Arc::new(Room { megabytes: AtomicU64::new(megabytes), seats: Mutex::default() })
    }

    /// There is so much now, if that is more.
    pub fn grow(&self, megabytes: u64) {
        self.megabytes.fetch_max(megabytes, Ordering::Relaxed);
    }

    fn megabytes(&self) -> u64 {
        self.megabytes.load(Ordering::Relaxed)
    }

    /// A place for a run of which so much is expected, when there is one beside what the others have or what is expected of them. Where nobody is, there always is.
    pub fn enter(self: &Arc<Room>, expected: u64) -> Option<Seated> {
        let mut seats = self.seats.lock().expect("no thread panicked");
        let taken: u64 = seats.values().map(|seat| seat.expected.max(seat.has)).sum();
        if !seats.is_empty() && taken + expected > self.megabytes() {
            return None;
        }
        Some(self.seated(&mut seats, expected))
    }

    /// The same for a runner that has run before and goes on with what it keeps: it has its memory already, whether there is a place or not.
    pub fn stay(self: &Arc<Room>, expected: u64) -> Seated {
        let mut seats = self.seats.lock().expect("no thread panicked");
        self.seated(&mut seats, expected)
    }

    fn seated(self: &Arc<Room>, seats: &mut BTreeMap<usize, Seat>, expected: u64) -> Seated {
        let number = seats.keys().last().map_or(0, |last| last + 1);
        seats.insert(number, Seat { expected, has: 0, since: Instant::now() });
        Seated { room: self.clone(), number }
    }
}

impl Seated {
    /// Say how much it has now. Whether it has to give way.
    fn has(&self, megabytes: u64) -> bool {
        let mut seats = self.room.seats.lock().expect("no thread panicked");
        if let Some(own) = seats.get_mut(&self.number) {
            own.has = megabytes;
        }
        let together: u64 = seats.values().map(|seat| seat.has).sum();
        let all: Vec<(usize, Seat)> = seats.iter().map(|(number, seat)| (*number, *seat)).collect();
        let first = gives_way(&all, Instant::now());
        seats.len() > 1 && together > self.room.megabytes() && first == Some(self.number)
    }
}

/// Which of these gives way: of those that have more than was expected of them the one that has run for the shortest time for each MiB that it leaves. One that has only what it was expected to have is none
/// of them, for it had its place.
fn gives_way(all: &[(usize, Seat)], now: Instant) -> Option<usize> {
    let lost = |seat: &Seat| now.duration_since(seat.since).as_secs_f64() / seat.has.max(1) as f64;
    let beyond = all.iter().filter(|(_, seat)| seat.has > seat.expected);
    beyond.min_by(|(_, a), (_, b)| lost(a).total_cmp(&lost(b))).map(|(number, _)| *number)
}

impl Drop for Seated {
    fn drop(&mut self) {
        if let Ok(mut seats) = self.room.seats.lock() {
            seats.remove(&self.number);
        }
    }
}

/// What the requests of a worker took.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Took {
    /// How long its runners could run: what they waited for a processor is no part of it.
    pub time: Duration,
    /// The most memory that its runner ever had, in MiB, where the system says it.
    pub megabytes: Option<u64>,
    /// It had to give way to others, so its last request has not ended, whatever is said of it.
    pub gave_way: bool,
}

/// One runner at a time, started when it is needed.
pub struct Worker {
    program: Program,
    limits: Limits,
    process: Option<Process>,
    /// Its place among others that share the memory.
    seat: Option<Seated>,
    took: Took,
}

struct Process {
    child: Child,
    input: ChildStdin,
    lines: Receiver<std::io::Result<String>>,
    /// All it wrote to its standard error, once it is closed.
    errors: Receiver<String>,
}

impl Worker {
    pub fn new(program: Program, limits: Limits) -> Worker {
        Worker { program, limits, process: None, seat: None, took: Took::default() }
    }

    /// One that shares the memory with others.
    pub fn seated(program: Program, limits: Limits, seat: Seated) -> Worker {
        let mut worker = Worker::new(program, limits);
        worker.seat = Some(seat);
        worker
    }

    /// Give it a place among others that share the memory, for what is asked from now on, or take it back.
    pub(crate) fn sit(&mut self, seat: Option<Seated>) {
        self.seat = seat;
    }

    /// Whether a runner is there that has answered what it was asked last, with whatever it keeps.
    pub(crate) fn is_there(&self) -> bool {
        self.process.is_some()
    }

    /// Have what is asked from now on stop at these limits.
    pub(crate) fn limit(&mut self, limits: Limits) {
        self.limits = limits;
    }

    /// What its requests took since somebody asked for it last.
    pub fn took(&mut self) -> Took {
        let mut took = std::mem::take(&mut self.took);
        // The system keeps the most that a process ever had, so that it is asked once, and not behind each request.
        if let Some(process) = &self.process {
            took.megabytes = took.megabytes.max(says(process.child.id(), "VmHWM:"));
        }
        took
    }

    /// Ask one request and wait for how it ends. An error only if no runner can be started.
    pub fn ask<A: DeserializeOwned>(&mut self, request: &impl Serialize) -> Result<Outcome<A>> {
        self.ask_line(serde_json::to_string(request)?)
    }

    /// The same for a request that somebody has written down.
    pub(crate) fn ask_line<A: DeserializeOwned>(&mut self, mut line: String) -> Result<Outcome<A>> {
        // One that ended after its last answer is not this request's fault.
        if let Some(process) = &mut self.process
            && process.child.try_wait()?.is_some()
        {
            self.process = None;
        }
        let mut process = match self.process.take() {
            Some(process) => process,
            None => Process::start(&self.program)?,
        };
        // A line before the question is not its answer. Taking it for one would give every run after it
        // the answer of the run before.
        if let Ok(Ok(line)) = process.lines.try_recv() {
            let why = format!("it wrote `{}` when nothing was asked", excerpt(&line));
            return Ok(Outcome::Broken(process.end(&why)));
        }
        line.push('\n');
        // If the runner is gone, reading says so.
        let _ = process.input.write_all(line.as_bytes()).and_then(|()| process.input.flush());
        let (outcome, took) = process.answer(self.limits, self.seat.as_ref());
        self.took.time += took.time;
        self.took.megabytes = self.took.megabytes.max(took.megabytes);
        self.took.gave_way |= took.gave_way;
        match outcome {
            Outcome::Answer(_) => self.process = Some(process),
            Outcome::Broken(why) => return Ok(Outcome::Broken(process.end(&why))),
            _ => process.stop(),
        }
        Ok(outcome)
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        if let Some(process) = self.process.take() {
            process.stop();
        }
    }
}

impl Process {
    fn start(program: &Program) -> Result<Process> {
        let mut command = program.command();
        command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
        let mut child = command.spawn().with_context(|| format!("starting {}", program.path.display()))?;
        let input = child.stdin.take().context("no standard input")?;
        let output = child.stdout.take().context("no standard output")?;
        let mut stderr = child.stderr.take().context("no standard error")?;
        let (send, lines) = sync_channel(1);
        std::thread::spawn(move || {
            for line in BufReader::new(output).lines() {
                if send.send(line).is_err() {
                    break;
                }
            }
        });
        let (send, errors) = sync_channel(1);
        std::thread::spawn(move || {
            let mut text = Vec::new();
            let _ = stderr.read_to_end(&mut text);
            let _ = send.send(String::from_utf8_lossy(&text).trim().to_string());
        });
        Ok(Process { child, input, lines, errors })
    }

    fn answer<A: DeserializeOwned>(&mut self, limits: Limits, seat: Option<&Seated>) -> (Outcome<A>, Took) {
        let process = self.child.id();
        let mut gave_way = false;
        let look = || {
            if let Some(used) = memory(process).filter(|used| *used > limits.memory) {
                return Err(used);
            }
            let own = seat.and_then(|seat| Some((seat, says(process, "RssAnon:")?)));
            if let Some((_, used)) = own.filter(|(seat, used)| seat.has(*used)) {
                gave_way = true;
                return Err(used);
            }
            Ok(())
        };
        let (received, time) = processors::receive_and_count(&self.lines, process, limits.time, look);
        let outcome = match received {
            Ok(Received::It(Ok(line))) => match serde_json::from_str(&line) {
                Ok(answer) => Outcome::Answer(answer),
                Err(why) => Outcome::Broken(format!("`{}` is no answer: {why}", excerpt(&line))),
            },
            Ok(Received::It(Err(why))) => Outcome::Broken(format!("its answer cannot be read: {why}")),
            Ok(Received::Nobody) => Outcome::Broken(String::new()),
            Ok(Received::TooLate) => Outcome::OutOfTime,
            Err(used) => Outcome::OutOfMemory(used),
        };
        // One that goes on is asked for its memory when somebody wants to know it (`Worker::took`).
        let goes_on = matches!(outcome, Outcome::Answer(_));
        let megabytes = if goes_on { None } else { says(process, "VmHWM:") };
        (outcome, Took { time, megabytes, gave_way })
    }

    /// Stop the runner, whatever it is doing.
    fn stop(mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }

    /// What to say about a runner that broke: `why`, or how it ended when it did by itself, and the
    /// last line of its standard error, or the one before a backtrace, whose addresses are others each time.
    fn end(mut self, why: &str) -> String {
        // It closed its output, so it is ending: give it the time to do it by itself.
        let mut had = Had::of(self.child.id());
        let most = Duration::from_secs(2);
        while why.is_empty() && matches!(self.child.try_wait(), Ok(None)) && had.until_now() < most {
            std::thread::sleep(Duration::from_millis(5));
        }
        let how = match self.child.try_wait() {
            Ok(Some(status)) if why.is_empty() => format!("the runner ended ({status})"),
            _ if why.is_empty() => "the runner closed its output".to_string(),
            _ => why.to_string(),
        };
        let _ = self.child.kill();
        // It is gone, and what it wrote is there: this only waits for the thread that reads it, or for one that it has left behind with its output.
        let errors = self.errors.recv_timeout(Duration::from_secs(10)).unwrap_or_default();
        let _ = self.child.wait();
        match errors.lines().take_while(|line| !BACKTRACES.contains(line)).last() {
            Some(last) => format!("{how}: {}", excerpt(last)),
            None => how,
        }
    }
}

/// What stands above a backtrace: in Lean's, and in Node's.
const BACKTRACES: [&str; 2] = ["backtrace:", "----- Native stack trace -----"];

/// The resident memory of a process in MiB, where the system says it.
fn memory(pid: u32) -> Option<u64> {
    says(pid, "VmRSS:")
}

/// What the system says of the memory of a process, in MiB: `VmRSS:` for what it has, `VmHWM:` for the most that it ever had, and `RssAnon:` for what it has without the files that all runners share.
fn says(pid: u32, name: &str) -> Option<u64> {
    // Asked for first: behind this, what the system says is its own.
    if !processors::has_begun(pid) {
        return None;
    }
    let status = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let line = status.lines().find_map(|l| l.strip_prefix(name))?;
    Some(line.trim().strip_suffix(" kB")?.trim().parse::<u64>().ok()? / 1024)
}

/// The start of a long text.
pub fn excerpt(text: &str) -> String {
    match text.char_indices().nth(200) {
        Some((end, _)) => format!("{}…", &text[..end]),
        None => text.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use std::ffi::OsStr;

    use super::*;

    /// A stand-in for the runner: `sh` running one line for each line it reads.
    fn stand_in(script: &str) -> Worker {
        let script = format!("while read -r line; do {script}; done");
        let program = Program { path: "sh".into(), args: vec!["-c".into(), script] };
        // Long enough for what `sh` starts, which can wait for a processor while `sh` only waits for it.
        Worker::new(program, Limits { steps: 1, time: Duration::from_secs(60), memory: 4096 })
    }

    fn request() -> Request {
        Request {
            test: "a.js".into(),
            mode: "strict",
            preludes: vec!["assert.js".into()],
            steps: 7,
            can_block: None,
            parse: false,
        }
    }

    /// spec 004 FR10: of those that have more than was expected of them the one gives way of which least is lost: not one that is nearly done for one that has begun, nor a small one that leaves nothing for a
    /// large one. Whoever has what it was expected to have stays.
    #[test]
    fn who_gives_way_loses_least() {
        let now = Instant::now() + Duration::from_secs(10_000);
        let of = |all: &[(u64, u64, u64)]| {
            let seat = |(expected, has, seconds): &(u64, u64, u64)| Seat {
                expected: *expected,
                has: *has,
                since: now - Duration::from_secs(*seconds),
            };
            gives_way(&all.iter().map(seat).enumerate().collect::<Vec<_>>(), now)
        };
        // Nine of AV1's streams had 2,500 MB each, of which 512 were expected, and the one that had most had run for 5,050 s.
        assert_eq!(of(&[(512, 2_510, 5_050), (512, 2_400, 900), (512, 2_450, 4_000)]), Some(1));
        assert_eq!(of(&[(512, 600, 10), (512, 2_500, 20)]), Some(1));
        assert_eq!(of(&[(2_500, 2_500, 1), (512, 2_500, 5_000)]), Some(1));
        assert_eq!(of(&[(2_500, 2_500, 1), (512, 512, 1)]), None);
    }

    /// spec 004 FR10: long runs share the memory by what is expected of each, and not by what it may take. When they have more than there is, one of those that have more than that gives way; it has not ended, and
    /// can go again with a place for more. One that is alone never has to.
    #[test]
    fn long_runs_give_way_where_there_is_no_room() {
        let room = Room::new(100);
        let (one, two) = (room.enter(40).unwrap(), room.enter(50).unwrap());
        assert!(room.enter(20).is_none());
        assert!(!one.has(30) && !two.has(60), "together they have 90");
        assert!(room.enter(5).is_none(), "the second has more than was expected of it");
        assert!(!two.has(50) && one.has(53), "together 103, and only the first has more than was expected");
        drop(one);
        assert!(!two.has(1_000));
        assert!(room.enter(1).is_none());
        drop(two);
        let alone = room.enter(5_000).unwrap();
        assert!(!alone.has(9_000));
        // Who goes on with what it keeps has its memory already.
        assert!(room.enter(1).is_none());
        assert!(!room.stay(1).has(1));
        drop(alone);

        // A runner that has to give way is stopped, and what it said is not taken for its end. The other one has no more than was expected of it, so that it is this one in whatever moment somebody looks: with 95 it was so only while the shell
        // had the 155 MB that it takes for a moment to make its text of 80, and otherwise this waited for a minute (Jan 1 2027).
        let (other, own) = (room.enter(60).unwrap(), room.enter(10).unwrap());
        assert!(!other.has(60));
        let mut worker = stand_in("x=$(head -c 80000000 /dev/zero | tr '\\0' a); sleep 60");
        worker.seat = Some(own);
        assert!(matches!(worker.ask::<Answer>(&request()).unwrap(), Outcome::OutOfMemory(_)));
        let took = worker.took();
        assert!(took.gave_way && took.megabytes.is_some_and(|most| most > 10), "{took:?}");
        assert_eq!(worker.took(), Took::default());
    }

    const ANSWER: &str = r#"{"completion":"throw","in":null,"error":{"name":"TypeError","message":"m"},"printed":["a"],"async":"done","steps":3,"recomputed":0}"#;

    /// spec 004 FR4, FR10: a runner that has not begun its program has the memory of whoever started it, and is not ended for that; what it has itself is known as soon as it begins.
    #[test]
    fn a_runner_has_no_memory_before_its_program_begins() {
        // A shell in brackets has begun no program of its own; behind `exec` it has.
        let script = "exec 3<&0; (read line <&3; exec cat <&3) & echo $!; wait";
        let mut shell = Command::new("sh")
            .args(["-c", script])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut said = String::new();
        BufReader::new(shell.stdout.take().unwrap()).read_line(&mut said).unwrap();
        let inner = said.trim().parse().unwrap();
        assert_eq!((memory(inner), says(inner, "VmHWM:")), (None, None));
        let mut input = shell.stdin.take().unwrap();
        input.write_all(b"now\n").unwrap();
        for _ in 0..2_000 {
            if memory(inner).is_some() {
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        assert!(memory(inner).is_some());
        drop(input);
        shell.wait().unwrap();
    }

    /// spec 015 FR17, spec 004 FR18: a runner is started with the stack that a deep text needs, however it is started. Without
    /// it a text of millions of nested nodes ends the runner with a stack overflow.
    #[test]
    fn a_runner_is_given_room_to_recurse() {
        let script = r#"printf '{"completion":"normal","in":null,"error":null,"printed":["%s"],"async":null,"steps":1,"recomputed":0}\n' "$LEAN_STACK_SIZE_KB""#;
        let mut worker = stand_in(script);
        let said = worker.ask::<Answer>(&request()).unwrap();
        let Outcome::Answer(answer) = said else { panic!("{said:?}") };
        assert_eq!(answer.printed, [STACK.to_string()]);
        // Whatever else starts one says it too: the protocol check starts a runner on the command line.
        let mut command = Command::new("sh");
        with_room_to_recurse(&mut command);
        let given: Vec<_> = command.get_envs().collect();
        assert_eq!(given, [(OsStr::new("LEAN_STACK_SIZE_KB"), Some(OsStr::new(&STACK.to_string()[..])))]);
    }

    /// spec 004 FR18: a request and an answer have exactly the fields of the protocol.
    #[test]
    fn runner_protocol_fields() {
        assert_eq!(
            serde_json::to_string(&request()).unwrap(),
            r#"{"test":"a.js","mode":"strict","preludes":["assert.js"],"steps":7}"#
        );
        let answer: Answer = serde_json::from_str(ANSWER).unwrap();
        assert_eq!(
            (answer.completion, answer.steps, answer.async_),
            (Completion::Throw, 3, Some(AsyncEnd::Done))
        );
        for (completion, name) in [
            (Completion::Normal, "normal"),
            (Completion::ParseError, "parse-error"),
            (Completion::EarlyError, "early-error"),
            (Completion::ResolutionError, "resolution-error"),
            (Completion::OutOfSteps, "out-of-steps"),
            (Completion::Limit, "limit"),
            (Completion::AssertFailed, "assert-failed"),
            (Completion::Unsupported, "unsupported"),
        ] {
            let answer: Answer = serde_json::from_str(&ANSWER.replace("throw", name)).unwrap();
            assert_eq!(answer.completion, completion);
        }
        for bad in [ANSWER.replace("\"steps\":3", "\"steps\":3,\"x\":1"), ANSWER.replace("throw", "thrown")] {
            assert!(serde_json::from_str::<Answer>(&bad).is_err());
        }
    }

    /// spec 004 FR4, FR18: a runner ends at its first panic. Its case is a crash, which says what Lean said and no addresses. Node says why
    /// it ends in the same way.
    #[test]
    fn a_panic_ends_the_runner() {
        for (heading, said) in [
            ("backtrace:", "Error: index out of bounds"),
            ("----- Native stack trace -----", "FATAL ERROR: x"),
        ] {
            let mut worker = stand_in(&format!(
                "[ \"$LEAN_ABORT_ON_PANIC\" = 1 ] && {{ \
                 printf '%s\\n' '{said}' '{heading}' 'run(+0x1cd607) [0x55e9]' >&2; exit 134; }}"
            ));
            match worker.ask::<Answer>(&request()).unwrap() {
                Outcome::Broken(why) => assert!(why.ends_with(&format!(": {said}")), "{why}"),
                other => panic!("{other:?}"),
            }
        }
    }

    /// spec 004 FR18: one process answers many requests, in order.
    #[test]
    fn one_runner_answers_many_requests() {
        let mut worker = stand_in(&format!("n=$((n+1)); printf '%s\\n' '{ANSWER}' | sed \"s/:3/:$n/\""));
        for n in 1..=3 {
            match worker.ask::<Answer>(&request()).unwrap() {
                Outcome::Answer(answer) => assert_eq!(answer.steps, n),
                other => panic!("{other:?}"),
            }
        }
        // What all of them took is there for who asks once behind them.
        let took = worker.took();
        assert!(!took.time.is_zero() && (took.megabytes.is_some() || !cfg!(target_os = "linux")), "{took:?}");
    }

    /// spec 004 FR4: a runner that hangs, crashes, takes too much memory or answers nonsense gives
    /// that outcome for its request, and the next request gets a new runner.
    #[test]
    fn broken_runners_are_replaced() {
        let mut hangs = stand_in("exec sleep 60");
        hangs.limits.time = Duration::from_millis(400);
        assert_eq!(hangs.ask::<Answer>(&request()).unwrap(), Outcome::OutOfTime);
        let mut crashes = stand_in("echo oops >&2; kill -9 $$");
        for _ in 0..2 {
            match crashes.ask::<Answer>(&request()).unwrap() {
                Outcome::Broken(why) => assert!(why.contains("signal: 9") && why.ends_with("oops"), "{why}"),
                other => panic!("{other:?}"),
            }
        }
        let mut nonsense = stand_in("echo hello");
        assert!(
            matches!(nonsense.ask::<Answer>(&request()).unwrap(), Outcome::Broken(why) if why.contains("`hello`"))
        );
        if memory(std::process::id()).is_some() {
            let mut big = stand_in("exec sleep 60");
            big.limits.memory = 0;
            assert!(matches!(big.ask::<Answer>(&request()).unwrap(), Outcome::OutOfMemory(_)));
        }
    }

    /// spec 004 FR18: a runner that writes two lines for one request is stopped before its second line is
    /// taken for the answer to the next.
    #[test]
    fn answers_are_not_shifted() {
        let mut twice = stand_in(&format!("printf '%s\\n%s\\n' '{ANSWER}' '{ANSWER}'"));
        assert!(matches!(twice.ask::<Answer>(&request()).unwrap(), Outcome::Answer(_)));
        // The second line came with the first one, and this process needs a moment to take it.
        let mut had = Had::of(std::process::id());
        while had.until_now() < Duration::from_millis(100) {
            std::thread::sleep(Duration::from_millis(10));
        }
        match twice.ask::<Answer>(&request()).unwrap() {
            Outcome::Broken(why) => assert!(why.contains("when nothing was asked"), "{why}"),
            other => panic!("{other:?}"),
        }
        assert!(matches!(twice.ask::<Answer>(&request()).unwrap(), Outcome::Answer(_)));
    }

    /// spec 002 FR13: when there is no runner, nothing is reported as run.
    #[test]
    fn a_missing_runner_is_an_error() {
        let program = Program { path: "/no/such/runner".into(), args: vec![] };
        let limits = Limits { steps: 1, time: Duration::from_secs(1), memory: 1 };
        assert!(Worker::new(program, limits).ask::<Answer>(&request()).is_err());
    }
}
