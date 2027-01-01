//! Where a step of a landing runs that can open only what it names of a checkout, and whether a suite that ran there is good (spec 004 FR10).
//!
//! A suite that has passed is not run again while everything that decides how it ends is the same (`cargo xtask`, `passed`). What decides it is its program with the words of its call, the files and inputs that it can open, and what is here: what
//! makes the place, and what reads the end. So this is a crate by itself and uses none of ours. It was in `cargo xtask` until Jan 1 2027, where it reached 68 of 77 modules by what uses what, and a change of any of them ran every suite again.
//!
//! A place is a mount namespace, in which the checkout is a directory of the same name with what the step names, each as it is, and with something that nobody can open for all the rest. Where the system gives none, there is none.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::os::unix::fs::PermissionsExt as _;
use std::os::unix::process::CommandExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context as _, Result, bail, ensure};
use serde::Deserialize;

/// What a step may open of the checkout, by paths from the root.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Place {
    pub reads: BTreeSet<String>,
    /// The directories that it writes into.
    pub writes: BTreeSet<String>,
}

/// The first word of a program when it is what makes the place, in a namespace that it has for itself: it calls `inside` before anything else.
pub const INSIDE: &str = "--inside";

/// What nobody can open.
const CLOSED: u32 = 0o000;

/// A directory for what makes a place, beside the checkout's own. It is gone with this.
pub struct Made(PathBuf);

impl Drop for Made {
    fn drop(&mut self) {
        // What is closed in it is opened again, or it could not be removed.
        fn open(directory: &Path) {
            let _ = std::fs::set_permissions(directory, std::fs::Permissions::from_mode(0o700));
            for entry in std::fs::read_dir(directory).into_iter().flatten().flatten() {
                if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                    open(&entry.path());
                }
            }
        }
        open(&self.0);
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Place {
    /// The same command where it can open nothing else of the checkout, with what has to stay until it is over. `known` are the paths of all that git knows there. None where the system gives no such place. This program makes it: its `main` calls
    /// `inside`.
    pub fn around(&self, root: &Path, known: &[&str], command: &Command) -> Result<Option<(Command, Made)>> {
        self.made_by(&std::env::current_exe().context("finding this program")?, root, known, command)
    }

    fn made_by(
        &self,
        maker: &Path,
        root: &Path,
        known: &[&str],
        command: &Command,
    ) -> Result<Option<(Command, Made)>> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        if !can_be_made() {
            return Ok(None);
        }
        let started_in = command.get_current_dir().unwrap_or(root);
        let root = root.canonicalize().context("finding the checkout")?;
        let number = NEXT.fetch_add(1, Ordering::Relaxed);
        let made = Made(std::env::temp_dir().join(format!("lean-web-place-{}-{number}", std::process::id())));
        let skeleton = made.0.join("checkout");
        std::fs::create_dir_all(&skeleton).with_context(|| format!("creating {}", skeleton.display()))?;
        // What is written into a directory that is not there would be gone with the place.
        for path in &self.writes {
            std::fs::create_dir_all(root.join(path)).with_context(|| format!("creating {path}"))?;
        }
        let mut mounts = String::new();
        for (path, is_open) in self.parts(&root, known) {
            let (from, to) = (root.join(&path), skeleton.join(&path));
            let is_directory = from.is_dir();
            std::fs::create_dir_all(to.parent().context("it is in a directory")?)?;
            if is_directory { std::fs::create_dir(&to) } else { std::fs::write(&to, "") }
                .with_context(|| format!("creating {}", to.display()))?;
            if is_open {
                writeln!(mounts, "{} {} none rbind 0 0", in_a_table(&from)?, in_a_table(&to)?)?;
            } else {
                std::fs::set_permissions(&to, std::fs::Permissions::from_mode(CLOSED))?;
            }
        }
        // Over the checkout at the end: until then the real one is there to be taken from.
        writeln!(mounts, "{} {} none rbind 0 0", in_a_table(&skeleton)?, in_a_table(&root)?)?;
        let table = made.0.join("mounts");
        std::fs::write(&table, mounts).with_context(|| format!("writing {}", table.display()))?;
        let mut inside = Command::new("unshare");
        inside.args(["--user", "--map-root-user", "--mount", "--"]);
        inside.arg(maker).arg(INSIDE).arg(&table);
        inside.arg(command.get_program()).args(command.get_args());
        inside.current_dir(started_in);
        for (name, value) in command.get_envs() {
            match value {
                Some(value) => inside.env(name, value),
                None => inside.env_remove(name),
            };
        }
        Ok(Some((inside, made)))
    }

    /// Everything that the place has, each with whether it is open. What git knows and the step does not name is there and closed, as the topmost directory in which nothing is open.
    fn parts(&self, root: &Path, known: &[&str]) -> BTreeMap<String, bool> {
        let named: BTreeSet<&str> =
            self.reads.iter().chain(&self.writes).map(|path| path.trim_end_matches('/')).collect();
        let is_in = |path: &str| {
            path.match_indices('/').any(|(at, _)| named.contains(&path[..at])) || named.contains(path)
        };
        let mut all: BTreeMap<String, bool> = BTreeMap::new();
        for path in &named {
            // What is in one that is there already is there with it.
            let is_there = path.rsplit_once('/').is_some_and(|(around, _)| is_in(around));
            if !is_there && root.join(path).exists() {
                all.insert(path.to_string(), true);
            }
        }
        for path in known.iter().filter(|path| !is_in(path)) {
            let mut ends = path.match_indices('/').map(|(at, _)| at).chain([path.len()]);
            let has_open = |start: &str| {
                named.iter().any(|own| own.strip_prefix(start).is_some_and(|rest| rest.starts_with('/')))
            };
            if let Some(end) = ends.find(|end| !has_open(&path[..*end])) {
                all.insert(path[..end].to_string(), false);
            }
        }
        all
    }
}

/// A path as a line of a table of mounts has it.
fn in_a_table(path: &Path) -> Result<String> {
    let path = path.to_str().context("a path in UTF-8")?;
    ensure!(!path.contains(['\n', '\\']), "`{path}` cannot be mounted");
    Ok(path.replace(' ', "\\040").replace('\t', "\\011"))
}

/// This program between `unshare` and the command of a step: it makes the place, and is that command then, as whoever had started it and with no right of its own. None when it was started for something else.
pub fn inside() -> Option<Result<ExitCode>> {
    let mut words = std::env::args_os().skip(1);
    if words.next().as_deref() != Some(OsStr::new(INSIDE)) {
        return None;
    }
    Some(make(words.collect()))
}

fn make(words: Vec<OsString>) -> Result<ExitCode> {
    let [table, program, args @ ..] = &words[..] else { bail!("{INSIDE} <table> <program> …") };
    let directory = std::env::current_dir().context("where this was started")?;
    let mut mount = Command::new("mount");
    let mounted = mount.args(["--all", "--fstab"]).arg(table).output().context("starting mount")?;
    ensure!(
        mounted.status.success(),
        "making the place of a step: {}",
        String::from_utf8_lossy(&mounted.stderr).trim()
    );
    // By its name: what stands there now is another directory than where this was started.
    let mut command = Command::new("unshare");
    let (user, group) = (ids().0.to_string(), ids().1.to_string());
    command.args(["--user", &format!("--map-user={user}"), &format!("--map-group={group}"), "--"]);
    command.arg(program).args(args).current_dir(directory);
    Err(command.exec()).context("starting a step in its place")
}

/// Who has started this, as the files say that `unshare` maps: the real ones, by what the system says of the first line of the map.
fn ids() -> (u32, u32) {
    let of = |file: &str| {
        let text = std::fs::read_to_string(file).unwrap_or_default();
        text.split_whitespace().nth(1).and_then(|id| id.parse().ok()).unwrap_or(0)
    };
    (of("/proc/self/uid_map"), of("/proc/self/gid_map"))
}

/// Whether the system gives such a place.
fn can_be_made() -> bool {
    let mut tried = Command::new("unshare");
    tried.args(["--user", "--map-root-user", "--mount", "mount", "-t", "tmpfs", "none", "/tmp"]);
    tried.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
    tried.status().is_ok_and(|status| status.success())
}

/// Of how a suite went, what decides whether that is good. Its program writes the rest beside it.
#[derive(Deserialize)]
struct Ended {
    /// Runs that do not end as the expectations say.
    unexpected: usize,
    /// Lines of the expectations that are not true any more.
    stale: usize,
}

/// Start the program of a suite, which writes how it went into this file, and say whether that is good: nothing is unexpected, and no line of the expectations is untrue. One that could not run is an error.
pub fn goes_well(command: &mut Command, summary: &Path) -> Result<bool> {
    // What another run has left there says nothing of this one.
    match std::fs::remove_file(summary) {
        Err(why) if why.kind() != std::io::ErrorKind::NotFound => {
            return Err(why).with_context(|| format!("removing {}", summary.display()));
        }
        _ => {}
    }
    let status = command.status().context("starting the program of the suite")?;
    ensure!(matches!(status.code(), Some(0 | 1)), "it could not run ({status})");
    let text = std::fs::read_to_string(summary).with_context(|| format!("reading {}", summary.display()))?;
    let Ended { unexpected, stale } =
        serde_json::from_str(&text).with_context(|| format!("reading {}", summary.display()))?;
    Ok(unexpected == 0 && stale == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A directory with files for one test, which is gone with this.
    struct Scratch(PathBuf);

    impl Scratch {
        fn new(name: &str, files: &[(&str, &str)]) -> Scratch {
            let root = std::env::temp_dir().join(format!("lean-web-places-{name}-{}", std::process::id()));
            for (path, text) in files {
                let path = root.join(path);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, text).unwrap();
            }
            Scratch(root)
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn set(all: &[&str]) -> BTreeSet<String> {
        all.iter().map(ToString::to_string).collect()
    }

    /// spec 004 FR10: a step in its place reads what it names, and nothing else of the checkout that git knows: there it finds what it cannot open. What it writes into its own directory is there after it. Where the
    /// system gives no such place, this says nothing.
    #[test]
    fn a_step_in_its_place_opens_only_what_it_names() {
        if !can_be_made() {
            eprintln!("this system gives no place of its own to a step");
            return;
        }
        let files = [("named/one", "one\n"), ("other/two", "two\n"), ("three", "three\n")];
        let scratch = Scratch::new("opens", &files);
        let root = &scratch.0;
        let place = Place { reads: set(&["named/"]), writes: set(&["out"]) };
        let run = |script: &str| {
            let mut command = Command::new("sh");
            command.args(["-c", script]).current_dir(root);
            // This program has the test harness in its `main`: it makes the place as the test below, which does nothing where nobody has started it for that.
            let maker = std::env::current_exe().unwrap();
            let (command, made) =
                place.made_by(&maker, root, &files.map(|(path, _)| path), &command).unwrap().unwrap();
            let output = as_the_test(&command).output().unwrap();
            drop(made);
            // The harness says first that it runs one test, and then it is the command.
            let said = String::from_utf8_lossy(&output.stdout).lines().last().unwrap_or_default().to_string();
            (output.status.success(), said)
        };
        assert_eq!(run("cat named/one"), (true, "one".to_string()));
        assert!(!run("cat other/two").0 && !run("cat three").0 && !run("ls other").0);
        assert_eq!(run("echo made > out/it && cat out/it"), (true, "made".to_string()));
        assert_eq!(std::fs::read_to_string(root.join("out/it")).unwrap(), "made\n");
        // Outside of it everything is as it was.
        assert_eq!(std::fs::read_to_string(root.join("other/two")).unwrap(), "two\n");
    }

    /// `unshare … <this program> --inside <table> <program> …` as `unshare … <this program> --exact tests::makes_a_place` with the words behind it in a variable.
    fn as_the_test(command: &Command) -> Command {
        let words: Vec<String> = command.get_args().map(|word| word.to_string_lossy().into_owned()).collect();
        let at = words.iter().position(|word| word == INSIDE).unwrap();
        let mut own = Command::new(command.get_program());
        own.args(&words[..at]).args(["--exact", "tests::makes_a_place", "--nocapture", "--quiet"]);
        own.env(WORDS, words[at + 1..].join("\u{1f}"));
        own.current_dir(command.get_current_dir().unwrap());
        own
    }

    /// The words of a place to be made, for the test that makes it.
    const WORDS: &str = "LEAN_WEB_TEST_PLACE";

    /// spec 004 FR10: what `cargo xtask --inside` does, as a test that `a_step_in_its_place_opens_only_what_it_names` starts where `unshare` has made the namespace; otherwise nothing.
    #[test]
    fn makes_a_place() {
        let Ok(words) = std::env::var(WORDS) else { return };
        let words: Vec<OsString> = words.split('\u{1f}').map(OsString::from).collect();
        // It becomes the command, and does not come back unless it could not.
        let error = make(words).unwrap_err();
        panic!("{error:#}");
    }

    /// spec 004 FR10: what a place has of a checkout: what is named, and all that git knows besides, closed, as the topmost directory in which nothing is open.
    #[test]
    fn a_place_has_everything_and_opens_what_is_named() {
        let files = ["a/b/one", "a/b/two", "a/c/three", "d/four", "e/f/five", "six", "a/b/g/seven"];
        let scratch = Scratch::new("has", &files.map(|path| (path, "x")));
        let of = |reads: &[&str], writes: &[&str]| {
            let all = Place { reads: set(reads), writes: set(writes) }.parts(&scratch.0, &files);
            let of = |is_open: bool| -> Vec<String> {
                all.iter().filter(|(_, is)| **is == is_open).map(|(path, _)| path.clone()).collect()
            };
            (of(true).join(" "), of(false).join(" "))
        };
        assert_eq!(of(&["a/b/", "six", "nobody"], &[]), ("a/b six".into(), "a/c d e".into()));
        assert_eq!(of(&["a/b/one", "a/b/g"], &["e"]), ("a/b/g a/b/one e".into(), "a/b/two a/c d six".into()));
        assert_eq!(of(&["a", "a/b/one"], &[]), ("a".into(), "d e six".into()));
        assert_eq!(of(&[], &[]), (String::new(), "a d e six".into()));
    }

    /// spec 004 FR4, FR5: a suite is good when nothing is unexpected and no line of its expectations is untrue, by what its program has written in this run; one that wrote nothing, or ended otherwise than with 0 or 1, could not run.
    #[test]
    fn a_suite_is_good_when_nothing_is_unexpected_or_stale() {
        let scratch = Scratch::new("good", &[("summary.json", r#"{"unexpected":0,"stale":0}"#)]);
        let file = scratch.0.join("summary.json");
        let run =
            |script: &str| goes_well(Command::new("sh").args(["-c", script]).current_dir(&scratch.0), &file);
        let says = |text: &str, code: u8| run(&format!("echo '{text}' > summary.json; exit {code}"));
        assert!(says(r#"{"unexpected":0,"stale":0,"counts":{"pass":3},"reasons":[]}"#, 0).unwrap());
        assert!(!says(r#"{"unexpected":1,"stale":0}"#, 1).unwrap());
        assert!(!says(r#"{"unexpected":0,"stale":2}"#, 0).unwrap());
        assert!(run("true").is_err(), "what was there before is not of this run");
        assert!(says(r#"{"unexpected":0,"stale":0}"#, 2).is_err());
        assert!(says(r#"{"unexpected":0}"#, 0).is_err() && run("kill -9 $$").is_err());
    }
}
