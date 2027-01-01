//! `cargo xtask tests`: the tests of the crates, their programs at the same time. `cargo test` runs one program after the other, and one
//! test that reads a long text keeps the programs of all other crates waiting (spec 002 FR10).

use std::cmp::Reverse;
use std::path::PathBuf;
use std::process::{Command, ExitStatus, Stdio};
use std::sync::{Condvar, Mutex, PoisonError};
use std::time::Instant;

use anyhow::{Context as _, Result, ensure};
use serde::Deserialize;

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};
use crate::{clock, processes, reach};

/// Where the programs write while they run.
const LOGS: &str = "target/tests";

/// A program with the tests of a crate's library or of its program, as cargo has built it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Program {
    name: String,
    path: PathBuf,
    /// The directory of its crate, where cargo starts it.
    directory: PathBuf,
}

/// What cargo says of something that it has built.
#[derive(Debug, Deserialize)]
struct Built {
    reason: String,
    executable: Option<PathBuf>,
    manifest_path: Option<PathBuf>,
    target: Option<Target>,
    profile: Option<Profile>,
}

#[derive(Debug, Deserialize)]
struct Target {
    name: String,
    kind: Vec<String>,
}

#[derive(Debug, Deserialize)]
struct Profile {
    test: bool,
}

pub fn tests(repo: &Repo, args: &Args) -> Result<Verdict> {
    let days: Vec<(String, u64)> =
        args.values("on").iter().map(|day| Ok((day.clone(), clock::of_day(day)?))).collect::<Result<_>>()?;
    let crates = args.positional.iter().flat_map(|name| ["--package", name.as_str()]);
    let crates: Vec<&str> = if args.positional.is_empty() { vec!["--workspace"] } else { crates.collect() };
    let mut build = repo::cargo(repo);
    build.args(["test", "--quiet", "--no-run", "--message-format=json-render-diagnostics"]).args(&crates);
    let output = build.stderr(Stdio::inherit()).output().context("running cargo")?;
    if !output.status.success() {
        println!("the tests do not build");
        return Ok(Verdict::Fail);
    }
    let programs = programs(&String::from_utf8(output.stdout).context("cargo's messages")?)?;
    // What stands in comments is tested by a program that cargo makes and runs itself. A crate without a library has none.
    let mut comments = repo::cargo(repo);
    comments.args(["test", "--quiet", "--doc"]).args(&crates);
    let has_library = |name: &str| {
        let is_it =
            |program: &Program| program.name == name && program.directory.join("src/lib.rs").is_file();
        programs.iter().any(is_it)
    };
    let has_comments = args.positional.is_empty()
        || args.positional.iter().any(|name| has_library(&name.replace('-', "_")) || has_library(name));
    let processors = processors::share();
    let threads = |name: &str| threads_of(name, programs.len() * days.len().max(1), processors);
    if days.is_empty() {
        let jobs =
            programs.iter().map(|program| (program.name.clone(), threads(&program.name), command(program)));
        let comments = has_comments.then(|| ("what is in comments".to_string(), THREADS, comments));
        return run(repo, comments.into_iter().chain(jobs).collect(), processors);
    }
    let jobs = on_days(&programs, &days, command).into_iter();
    let jobs = jobs.map(|(name, command)| (format!("{} on {}", name.0, name.1), threads(name.0), command));
    run(repo, jobs.collect(), processors)
}

/// How many threads a program gets: a few, for most have only a few tests that take long, and that of `cargo xtask` half of all processors, for it has two fifths of the work (Jan 1 2027: 206 of 520 seconds of a processor, and with four
/// threads it was alone for half a minute). One that is alone gets all.
fn threads_of(name: &str, count: usize, processors: usize) -> usize {
    match (count, name) {
        (1, _) => processors.max(1),
        (_, reach::TOOLS) => THREADS.max(processors / 2),
        _ => THREADS,
    }
}

/// The same programs once for each of these days, each told its own: what a test says does not depend on it (spec 004 FR10).
fn on_days<'a>(
    programs: &'a [Program],
    days: &'a [(String, u64)],
    command: impl Fn(&Program) -> Command,
) -> Vec<((&'a str, &'a str), Command)> {
    let of = |(day, seconds): &'a (String, u64)| -> Vec<((&'a str, &'a str), Command)> {
        let on = |program: &'a Program| {
            let mut command = command(program);
            command.env(clock::ON, seconds.to_string());
            ((program.name.as_str(), day.as_str()), command)
        };
        programs.iter().map(on).collect()
    };
    days.iter().flat_map(of).collect()
}

/// The threads of a program with tests: most of its tests need one processor, and some start programs of their own.
const THREADS: usize = 4;

/// So many of the longest programs are named.
const LONGEST: usize = 6;

/// How a program ended: what it wrote, and how many seconds it took.
struct Ended {
    said: String,
    status: ExitStatus,
    seconds: f64,
}

/// Run all of them, each with its name and its threads, as many at once as these processors are enough for, and say how each ended; of one that found something, all that it wrote. Those with the most threads come first, for they take longest.
fn run(repo: &Repo, mut jobs: Vec<(String, usize, Command)>, processors: usize) -> Result<Verdict> {
    let logs = repo.path(LOGS);
    std::fs::create_dir_all(&logs).with_context(|| format!("creating {}", logs.display()))?;
    let (count, processors) = (jobs.len(), processors.max(1));
    jobs.iter_mut().for_each(|(_, threads, _)| *threads = (*threads).clamp(1, processors));
    jobs.sort_by_key(|(_, threads, _)| Reverse(*threads));
    let names: Vec<String> = jobs.iter().map(|(name, ..)| name.clone()).collect();
    let one = |i: usize, threads: usize, mut command: Command| -> Result<Ended> {
        let log = logs.join(format!("{i}.txt"));
        let output = std::fs::File::create(&log).with_context(|| format!("creating {}", log.display()))?;
        command.stdin(Stdio::null()).stdout(output.try_clone()?).stderr(output);
        for name in [processors::SHARE, "RUST_TEST_THREADS", "CARGO_BUILD_JOBS"] {
            command.env(name, threads.to_string());
        }
        let started = Instant::now();
        let status = command.status().with_context(|| format!("starting the tests of {}", names[i]))?;
        let seconds = started.elapsed().as_secs_f64();
        let said = std::fs::read(&log).with_context(|| format!("reading {}", log.display()))?;
        Ok(Ended { said: String::from_utf8_lossy(&said).into_owned(), status, seconds })
    };
    // The processors that nobody has now. Each program waits for its own, one after the other.
    let (free, given_back) = (Mutex::new(processors), Condvar::new());
    let done: Vec<Result<Ended>> = std::thread::scope(|scope| {
        let mut running = Vec::new();
        for (i, (_, threads, command)) in jobs.into_iter().enumerate() {
            let all = free.lock().unwrap_or_else(PoisonError::into_inner);
            let mut left =
                given_back.wait_while(all, |free| *free < threads).unwrap_or_else(PoisonError::into_inner);
            *left -= threads;
            let (one, free, given_back) = (&one, &free, &given_back);
            running.push(scope.spawn(move || {
                let ended = one(i, threads, command);
                *free.lock().unwrap_or_else(PoisonError::into_inner) += threads;
                given_back.notify_all();
                ended
            }));
        }
        running.into_iter().map(|one| one.join().expect("no thread panics here")).collect()
    });
    let mut tests = 0;
    let mut wrong = Vec::new();
    let mut took: Vec<(f64, &str)> = Vec::new();
    for (i, ended) in done.into_iter().enumerate() {
        let Ended { said, status, seconds } = ended?;
        took.push((seconds, names[i].as_str()));
        tests += passed(&said);
        // One that says of none how it ended has not run them.
        if !status.success() || !said.contains("test result: ") {
            println!("{}: {}\n{said}", names[i], processes::ended(status));
            wrong.push(names[i].as_str());
        }
    }
    println!("tests: {tests} passed, of {count} programs");
    // Whoever waits for them knows which ones to make quicker.
    took.sort_by(|a, b| b.0.total_cmp(&a.0));
    let longest: Vec<String> =
        took.iter().take(LONGEST).map(|(seconds, name)| format!("{name} {seconds:.1} s")).collect();
    println!("tests: the longest programs: {}", longest.join(", "));
    if !wrong.is_empty() {
        println!("tests: WRONG: {}", wrong.join(", "));
    }
    Ok(Verdict::pass_if(wrong.is_empty()))
}

/// How many tests passed, by the last lines of the programs: `test result: ok. 17 passed; 0 failed; …`.
fn passed(said: &str) -> usize {
    let counts = said
        .lines()
        .filter_map(|line| line.strip_prefix("test result: ")?.split_once(". ")?.1.split_once(" passed"));
    counts.filter_map(|(count, _)| count.parse::<usize>().ok()).sum()
}

/// The programs with tests among cargo's messages, one in each line.
fn programs(messages: &str) -> Result<Vec<Program>> {
    let mut found = Vec::new();
    for line in messages.lines().filter(|line| line.starts_with('{')) {
        let built: Built = serde_json::from_str(line).with_context(|| format!("cargo says `{line}`"))?;
        let (Some(path), Some(manifest), Some(target)) =
            (built.executable, built.manifest_path, built.target)
        else {
            continue;
        };
        // A program that tests run is built too, and is none of them.
        if built.reason != "compiler-artifact" || !built.profile.is_some_and(|profile| profile.test) {
            continue;
        }
        ensure!(!target.kind.is_empty(), "cargo says of `{}` no kind", target.name);
        let directory = manifest.parent().context("a manifest is in a directory")?.to_path_buf();
        found.push(Program { name: target.name, path, directory });
    }
    ensure!(!found.is_empty(), "cargo has built no program with tests");
    Ok(found)
}

/// Its tests, as cargo starts them: in the directory of the crate, which the environment names too.
fn command(program: &Program) -> Command {
    let mut command = Command::new(&program.path);
    command.arg("--quiet").current_dir(&program.directory).env("CARGO_MANIFEST_DIR", &program.directory);
    command.env("CARGO", std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string()));
    command
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR10, FR13: the programs with tests are those that cargo names as such, each in the directory of its crate; without one, nothing
    /// was tested.
    #[test]
    fn test_programs_are_found() {
        let line = |name: &str, executable: &str, is_test: bool| {
            format!(
                "{{\"reason\":\"compiler-artifact\",\"manifest_path\":\"/w/crates/{name}/Cargo.toml\",\"target\":{{\"name\":\"{name}\",\"kind\":[\"lib\"]}},\
                 \"profile\":{{\"test\":{is_test}}},\"executable\":{executable},\"fresh\":true}}"
            )
        };
        let messages = [
            "{\"reason\":\"build-script-executed\",\"package_id\":\"x\"}".to_string(),
            line("one", "\"/w/target/one-1\"", true),
            line("other", "\"/w/target/other\"", false),
            line("library", "null", true),
            "{\"reason\":\"build-finished\",\"success\":true}".to_string(),
        ];
        let found = programs(&messages.join("\n")).unwrap();
        assert_eq!(
            found,
            [Program {
                name: "one".into(),
                path: "/w/target/one-1".into(),
                directory: "/w/crates/one".into()
            }]
        );
        assert!(programs(&messages[2..].join("\n")).is_err());
        assert_eq!(
            passed(
                "running 2 tests\n..\ntest result: ok. 17 passed; 0 failed\n\ntest result: ok. 1 passed; 0"
            ),
            18
        );
    }

    /// spec 002 FR10: the program of `cargo xtask` has as many tests as all others together, so it gets half of the processors, and one that is alone gets all.
    #[test]
    fn a_program_gets_threads_for_its_tests() {
        let of = |count: usize, processors: usize| {
            ["notation", "xtask"].map(|name| threads_of(name, count, processors))
        };
        assert_eq!(of(80, 24), [4, 12]);
        assert_eq!(of(80, 4), [4, 4]);
        assert_eq!(of(1, 24), [24, 24]);
    }

    /// spec 004 FR10: on other days the same programs run, each once for each day, which it is told.
    #[test]
    fn a_program_runs_as_on_another_day() {
        let program = |name: &str| Program { name: name.into(), path: name.into(), directory: "/w".into() };
        let days = [("2028-02-29".to_string(), 7), ("2028-03-01".to_string(), 8)];
        let programs = [program("one"), program("two")];
        let all = on_days(&programs, &days, |program| Command::new(&program.path));
        let all: Vec<String> = all
            .iter()
            .map(|((name, day), command)| {
                let told = command.get_envs().map(|(name, value)| (name, value.unwrap()));
                format!("{name} on {day}: {:?} {:?}", command.get_program(), told.collect::<Vec<_>>())
            })
            .collect();
        let line = |name: &str, day: &str, seconds: u64| {
            format!("{name} on {day}: \"{name}\" [(\"LEAN_WEB_TESTS_ON\", \"{seconds}\")]")
        };
        assert_eq!(
            all,
            [
                line("one", "2028-02-29", 7),
                line("two", "2028-02-29", 7),
                line("one", "2028-03-01", 8),
                line("two", "2028-03-01", 8)
            ]
        );
    }

    /// spec 002 FR10, FR13: they run at the same time, what one says is shown when it found something, and one that ends without a word of how its
    /// tests ended is no pass.
    #[test]
    fn test_programs_run_at_once() {
        let repo =
            Repo { root: std::env::temp_dir().join(format!("lean-web-rust-tests-{}", std::process::id())) };
        std::fs::create_dir_all(&repo.root).unwrap();
        let program = |script: &str| {
            let mut command = Command::new("sh");
            command.args(["-c", script]).current_dir(&repo.root);
            command
        };
        let meet = |own: &str, other: &str| {
            format!(
                "touch {own}; n=0; while [ ! -e {other} ]; do sleep 0.01; n=$((n+1)); [ $n -lt 9000 ] || exit 7; done; echo 'test result: ok. 2 passed; 0 failed'"
            )
        };
        let on = |processors: usize, scripts: &[&str]| {
            let all = scripts.iter().map(|script| (script.to_string(), THREADS, program(script))).collect();
            run(&repo, all, processors).unwrap()
        };
        let of = |scripts: &[&str]| on(8, scripts);
        assert_eq!(of(&[&meet("x", "y"), &meet("y", "x")]), Verdict::Pass);
        // With one processor one after the other, each with one thread.
        let alone = "[ $RUST_TEST_THREADS = 1 ] && mkdir alone && sleep 0.05 && rmdir alone && echo 'test result: ok. 1 passed; 0 failed'";
        assert_eq!(on(1, &[alone, alone, alone]), Verdict::Pass);
        // One with many threads has them, and nobody else runs who would take one of these.
        let with = |threads: usize| {
            format!("[ $RUST_TEST_THREADS = {threads} ] && {}", alone.split_once("&& ").unwrap().1)
        };
        let all = [6, 2, 6].map(|threads| (threads.to_string(), threads, program(&with(threads))));
        assert_eq!(run(&repo, all.into(), 7).unwrap(), Verdict::Pass);
        assert_eq!(
            of(&[
                "echo 'test result: ok. 2 passed; 0 failed'",
                "echo 'test result: FAILED. 1 passed; 1 failed'; exit 101"
            ]),
            Verdict::Fail
        );
        assert_eq!(of(&["true"]), Verdict::Fail);
        std::fs::remove_dir_all(&repo.root).unwrap();
    }
}
