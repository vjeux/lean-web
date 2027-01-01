//! What has passed in a landing on this machine, by all that decides it (spec 004 FR10). A lot that fails at one step is checked again without the change that broke it, and every other step would say
//! once more what it said minutes before: of twelve landings in two hours four failed on Jan 1 2027.
//!
//! A step that is in the record under the same number is not run again, and the landing says so, with the commit and the time at which it passed. What its number has is all that it can open of the
//! checkout: it runs where everything else is there and closed (`Place`), so that it fails when it reads something that the number does not have, and is never taken for one that would say the same.
//! Only what passes is kept, and a cycle takes nothing from here.
//!
//! Such a place is a mount namespace, in which the checkout is a directory of the same name with what the step names, each as it is, and with something that nobody can open for all the rest. Where the
//! system gives none, the step runs as always, and nothing is kept of it.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
use std::os::unix::process::CommandExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context as _, Result, bail, ensure};
use serde::{Deserialize, Serialize};

use crate::repo::{self, Repo};
use crate::tree::Tree;
use crate::{answers, clock, fetch, reach};

/// Where the record is, a directory for each step with a file for each number, of which the newest few stay.
const KEPT: &str = "target/landing/passed";

/// How a step passed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Passed {
    /// The commit that was checked, and when, in seconds since 1970.
    pub commit: String,
    pub time: u64,
    /// How it went, for whoever reads the landing that takes this.
    pub said: String,
    /// A number for each part of what it could open, by the part's name, so that a landing that runs it again can say which are other ones.
    #[serde(default)]
    pub parts: BTreeMap<String, String>,
}

/// All that decides how a step ends, each part with its name.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Parts(Vec<(String, String)>);

impl Parts {
    pub fn add(&mut self, name: impl Into<String>, content: impl Into<String>) {
        self.0.push((name.into(), content.into()));
    }

    pub fn number(&self) -> String {
        answers::number_of_parts(&self.0)
    }

    /// A number for each part by itself.
    pub fn each(&self) -> BTreeMap<String, String> {
        self.0
            .iter()
            .map(|(name, text)| (name.clone(), answers::number_of_parts(&[(name.clone(), text.clone())])))
            .collect()
    }
}

/// Why a step runs again, by what differs from the last time that it passed here: the parts that are other ones, new or gone, at most a few of each; none where it never passed.
pub fn why_again(repo: &Repo, step: &str, parts: &BTreeMap<String, String>) -> Option<String> {
    let last = last_of(repo, step)?;
    let other: Vec<&str> = parts
        .iter()
        .filter(|(name, number)| last.parts.get(*name).is_some_and(|old| old != *number))
        .map(|(name, _)| name.as_str())
        .collect();
    let new: Vec<&str> =
        parts.keys().filter(|name| !last.parts.contains_key(*name)).map(String::as_str).collect();
    let gone: Vec<&str> =
        last.parts.keys().filter(|name| !parts.contains_key(*name)).map(String::as_str).collect();
    let shown = |what: &str, all: &[&str]| -> Option<String> {
        let more = if all.len() > SHOWN { format!(" and {} more", all.len() - SHOWN) } else { String::new() };
        (!all.is_empty()).then(|| {
            format!("{what} {}{more}", all.iter().take(SHOWN).copied().collect::<Vec<_>>().join(", "))
        })
    };
    let all: Vec<String> =
        [shown("other:", &other), shown("new:", &new), shown("gone:", &gone)].into_iter().flatten().collect();
    let all = if all.is_empty() { "nothing that its record names".to_string() } else { all.join("; ") };
    Some(format!(
        "{step} runs again: since it passed at {} ({}), {all}",
        last.commit,
        clock::minute_of(last.time)
    ))
}

/// So many parts are named of each kind.
const SHOWN: usize = 6;

/// How the step passed the last time here, whatever its number was.
fn last_of(repo: &Repo, step: &str) -> Option<Passed> {
    let place = place_of(repo, step);
    let newest = std::fs::read_dir(&place)
        .ok()?
        .flatten()
        .filter(|entry| !entry.file_name().to_string_lossy().starts_with('.'))
        .max_by_key(|entry| entry.metadata().and_then(|own| own.modified()).ok())?;
    serde_json::from_str(&std::fs::read_to_string(newest.path()).ok()?).ok()
}

fn place_of(repo: &Repo, step: &str) -> PathBuf {
    repo.path(KEPT).join(step.replace(['/', ' ', ':'], "-"))
}

/// How a step passed with this number, when it has.
pub fn of(repo: &Repo, step: &str, number: &str) -> Option<Passed> {
    let text = std::fs::read_to_string(place_of(repo, step).join(number)).ok()?;
    serde_json::from_str(&text).ok()
}

/// Keep that it has passed now.
pub fn keep(
    repo: &Repo,
    step: &str,
    number: &str,
    commit: &str,
    said: &str,
    parts: BTreeMap<String, String>,
) -> Result<()> {
    let passed =
        Passed { commit: commit.to_string(), time: clock::seconds()?, said: said.to_string(), parts };
    answers::keep(&place_of(repo, step), number, &serde_json::to_string(&passed)?)
}

impl Passed {
    /// What a landing says of a step that it does not run again.
    pub fn show(&self, step: &str) -> String {
        format!(
            "{step} has passed on {} with all that it can open as it is here ({}), and is not run again: {}",
            clock::minute_of(self.time),
            self.commit,
            self.said
        )
    }
}

/// What a step opens: paths of the checkout from its root, a directory with a `/` behind it, and the places of inputs, each with its hash beside it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Opens {
    pub reads: BTreeSet<String>,
    pub inputs: Vec<PathBuf>,
    /// The directories that it writes into.
    pub writes: BTreeSet<String>,
}

impl Opens {
    /// All that decides how a step ends, for the step that is called so, the programs that it finds on the machine, and this program, which starts it, each with its name. None where nobody knows
    /// one: an input has no hash beside it.
    pub fn parts(&self, repo: &Repo, tree: &Tree, step: &str) -> Result<Option<Parts>> {
        let mut parts = Parts::default();
        parts.add("the step", step);
        for directory in &self.inputs {
            let Some(stamp) = versions::stamp(directory) else { return Ok(None) };
            parts.add(directory.display().to_string(), stamp);
        }
        for path in &self.reads {
            let named = path.trim_end_matches('/');
            let is_in =
                |own: &str| own == named || own.strip_prefix(named).is_some_and(|rest| rest.starts_with('/'));
            let mut is_known = false;
            for (own, text) in tree.files.iter().filter(|(own, _)| is_in(own)) {
                is_known = true;
                parts.add(own, text);
            }
            for own in tree.binary.iter().filter(|own| is_in(own)) {
                is_known = true;
                parts.add(own, of_a_file(&repo.path(own))?);
            }
            // A program that was built here. A directory of those has no number: nobody knows what is in it.
            let there = repo.path(named);
            if !is_known && there.is_file() {
                parts.add(path, of_a_file(&there)?);
            } else {
                ensure!(
                    is_known || !there.exists(),
                    "{path} is in no commit, so nobody can say whether it is another one"
                );
            }
        }
        // What runs it of `cargo xtask`, and the packages from outside that that is built with; a change of another module runs it as before.
        parts.add("cargo xtask", reach::number_of_modules(tree, &["own_suites", "passed"]));
        parts.add("its packages", reach::number_of_packages(tree, reach::TOOLS)?);
        parts.add("the machine", of_the_machine());
        Ok(Some(parts))
    }

    /// Where a step runs that opens this. An input is there by the name by which the step is told of it, also where all of them are behind a link that leads out of the checkout.
    pub fn place(&self, repo: &Repo) -> Result<Place> {
        let inside = |path: &PathBuf| -> Result<String> {
            let own = path
                .strip_prefix(&repo.root)
                .with_context(|| format!("{} is not in the checkout", path.display()))?;
            Ok(own.to_str().context("a path in UTF-8")?.to_string())
        };
        let inputs: BTreeSet<String> = self.inputs.iter().map(inside).collect::<Result<_>>()?;
        Ok(Place { reads: self.reads.iter().cloned().chain(inputs).collect(), writes: self.writes.clone() })
    }
}

/// What a step finds of a machine, by what each says of itself: the compilers that some crates call, the system, and the variables by which they are another one.
fn of_the_machine() -> String {
    let says = |program: &str| repo::output(Command::new(program).arg("--version")).unwrap_or_default();
    let variables = ["CC", "CXX", "CARGO", "LEAN_WEB_COUNTS", "LEAN_WEB_WEBKIT_LIBRARIES"]
        .map(|name| (name, std::env::var_os(name)));
    let system = std::fs::read_to_string("/proc/sys/kernel/osrelease").unwrap_or_default();
    format!("{variables:?}\n{system}{}{}{}", says("cc"), says("c++"), says("rustc"))
}

/// What a step may open of the checkout, by paths from the root.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Place {
    pub reads: BTreeSet<String>,
    /// The directories that it writes into.
    pub writes: BTreeSet<String>,
}

/// The first word of this program when it is what makes the place, in a namespace that it has for itself.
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
    /// The same command where it can open nothing else of the checkout, with what has to stay until it is over. None where the system gives no such place.
    pub fn around(&self, repo: &Repo, tree: &Tree, command: &Command) -> Result<Option<(Command, Made)>> {
        self.made_by(&std::env::current_exe().context("finding this program")?, repo, tree, command)
    }

    /// The same, where this program makes it, which is `cargo xtask`.
    fn made_by(
        &self,
        maker: &Path,
        repo: &Repo,
        tree: &Tree,
        command: &Command,
    ) -> Result<Option<(Command, Made)>> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        if !can_be_made() {
            return Ok(None);
        }
        let root = repo.root.canonicalize().context("finding the checkout")?;
        let number = NEXT.fetch_add(1, Ordering::Relaxed);
        let made = Made(std::env::temp_dir().join(format!("lean-web-place-{}-{number}", std::process::id())));
        let skeleton = made.0.join("checkout");
        std::fs::create_dir_all(&skeleton).with_context(|| format!("creating {}", skeleton.display()))?;
        // What is written into a directory that is not there would be gone with the place.
        for path in &self.writes {
            std::fs::create_dir_all(root.join(path)).with_context(|| format!("creating {path}"))?;
        }
        let mut mounts = String::new();
        for (path, is_open) in self.places(repo, tree) {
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
        inside.current_dir(command.get_current_dir().unwrap_or(&repo.root));
        for (name, value) in command.get_envs() {
            match value {
                Some(value) => inside.env(name, value),
                None => inside.env_remove(name),
            };
        }
        Ok(Some((inside, made)))
    }

    /// Everything that the place has, each with whether it is open. What git knows and the step does not name is there and closed, as the topmost directory in which nothing is open.
    fn places(&self, repo: &Repo, tree: &Tree) -> BTreeMap<String, bool> {
        let named: BTreeSet<&str> =
            self.reads.iter().chain(&self.writes).map(|path| path.trim_end_matches('/')).collect();
        let is_in = |path: &str| {
            path.match_indices('/').any(|(at, _)| named.contains(&path[..at])) || named.contains(path)
        };
        let mut all: BTreeMap<String, bool> = BTreeMap::new();
        for path in &named {
            // What is in one that is there already is there with it.
            let is_there = path.rsplit_once('/').is_some_and(|(around, _)| is_in(around));
            if !is_there && repo.path(path).exists() {
                all.insert(path.to_string(), true);
            }
        }
        for path in tree.files.keys().chain(&tree.binary).filter(|path| !is_in(path)) {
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

/// This program between `unshare` and the command of a step: it makes the place, and is that command then, as whoever had started it and with no right of its own.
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
    repo::output(Command::new("mount").args(["--all", "--fstab"]).arg(table))
        .context("making the place of a step")?;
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

/// A number for a file by its bytes, such as a program, whatever it was built from.
fn of_a_file(path: &Path) -> Result<String> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    Ok(format!("{} {}", fetch::sha256(&bytes), std::fs::metadata(path)?.mode() & 0o111))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// spec 004 FR10: what runs a suite of `cargo xtask` is the modules that run it and what they use: a change of another one, as `stock`, runs it as before, and one of those runs it again.
    #[test]
    fn a_suite_is_run_by_what_runs_it() {
        let modules = [
            ("xtask/src/own_suites.rs", "use crate::{passed, suites};"),
            ("xtask/src/passed.rs", "use crate::repo;"),
            ("xtask/src/suites.rs", ""),
            ("xtask/src/repo.rs", ""),
            ("xtask/src/stock.rs", "use crate::repo;"),
            ("xtask/src/main.rs", "use crate::stock;"),
        ];
        let number = |changed: &str| {
            let files: Vec<(&str, String)> = modules
                .iter()
                .map(|(path, text)| {
                    (*path, if *path == changed { format!("{text} // another") } else { text.to_string() })
                })
                .collect();
            let files: Vec<(&str, &str)> = files.iter().map(|(path, text)| (*path, text.as_str())).collect();
            reach::number_of_modules(&Tree::of(&files), &["own_suites", "passed"])
        };
        let before = number("");
        assert_eq!(number("xtask/src/stock.rs"), before);
        assert_eq!(number("xtask/src/main.rs"), before);
        for path in
            ["xtask/src/own_suites.rs", "xtask/src/passed.rs", "xtask/src/suites.rs", "xtask/src/repo.rs"]
        {
            assert_ne!(number(path), before, "{path}");
        }
    }

    /// spec 004 FR10: a step that runs again in a landing says which of the parts of what it can open are other ones than when it passed here the last time, or new, or gone; one that never passed says nothing.
    #[test]
    fn a_step_that_runs_again_says_why() {
        let scratch = Scratch::new("why-again");
        let repo = &scratch.0;
        let parts = |all: &[(&str, &str)]| {
            let mut own = Parts::default();
            all.iter().for_each(|(name, text)| own.add(*name, *text));
            own
        };
        let before = parts(&[("cargo xtask", "1"), ("tests/profiles/png/a.case", "a"), ("the machine", "m")]);
        assert_eq!(why_again(repo, "images/png", &before.each()), None);
        keep(repo, "images/png", &before.number(), "abc", "3 runs", before.each()).unwrap();
        let now = parts(&[("cargo xtask", "2"), ("tests/profiles/png/b.case", "b"), ("the machine", "m")]);
        let said = why_again(repo, "images/png", &now.each()).unwrap();
        assert!(said.starts_with("images/png runs again: since it passed at abc ("), "{said}");
        assert!(
            said.ends_with(
                "other: cargo xtask; new: tests/profiles/png/b.case; gone: tests/profiles/png/a.case"
            ),
            "{said}"
        );
        assert!(
            why_again(repo, "images/png", &before.each()).unwrap().ends_with("nothing that its record names")
        );
    }

    /// spec 004 FR10: a step that passed is known by its number, and by that of no other step.
    #[test]
    fn what_has_passed_is_known_by_its_number() {
        let scratch = Scratch::new("passed");
        let repo = &scratch.0;
        let parts = |text: &str| {
            let mut parts = Parts::default();
            parts.add("a file", text);
            parts.number()
        };
        let (one, two) = (parts("1"), parts("2"));
        assert!(of(repo, "pdf/pages", &one).is_none());
        keep(repo, "pdf/pages", &one, "abc", "3 runs", BTreeMap::new()).unwrap();
        let passed = of(repo, "pdf/pages", &one).unwrap();
        assert_eq!((passed.commit.as_str(), passed.said.as_str()), ("abc", "3 runs"));
        assert!(of(repo, "pdf/pages", &two).is_none() && of(repo, "pdf/files", &one).is_none());
        // Somebody has changed what was kept, or it was cut off: nobody knows how it passed.
        std::fs::write(place_of(repo, "pdf/pages").join(&one), "{").unwrap();
        assert!(of(repo, "pdf/pages", &one).is_none());
    }

    /// spec 004 FR10: a step in its place reads what it names, and nothing else of the checkout that git knows: there it finds what it cannot open. What it writes into its own directory is there after it. Where the
    /// system gives no such place, this says nothing.
    #[test]
    fn a_step_in_its_place_opens_only_what_it_names() {
        if !can_be_made() {
            eprintln!("this system gives no place of its own to a step");
            return;
        }
        let scratch = Scratch::new("a-place");
        scratch.commit(
            &[("named/one", Some("one")), ("other/two", Some("two")), ("three", Some("three"))],
            "One",
        );
        let (repo, tree) = (&scratch.0, Tree::load(&scratch.0).unwrap());
        let place = Place { reads: ["named/".to_string()].into(), writes: ["out".to_string()].into() };
        let run = |script: &str| {
            let mut command = Command::new("sh");
            command.args(["-c", script]).current_dir(&repo.root);
            // This program has the test harness in its `main`: it makes the place as the test below, which does nothing where nobody has started it for that.
            let maker = std::env::current_exe().unwrap();
            let (command, made) = place.made_by(&maker, repo, &tree, &command).unwrap().unwrap();
            let mut command = as_the_test(command);
            let output = command.output().unwrap();
            drop(made);
            // The harness says first that it runs one test, and then it is the command.
            let said = String::from_utf8_lossy(&output.stdout).lines().last().unwrap_or_default().to_string();
            (output.status.success(), said)
        };
        assert_eq!(run("cat named/one"), (true, "one".to_string()));
        assert!(!run("cat other/two").0 && !run("cat three").0 && !run("ls other").0);
        assert_eq!(run("echo made > out/it && cat out/it"), (true, "made".to_string()));
        assert_eq!(std::fs::read_to_string(repo.path("out/it")).unwrap(), "made\n");
        // Outside of it everything is as it was.
        assert_eq!(std::fs::read_to_string(repo.path("other/two")).unwrap().trim(), "two");
    }

    /// `unshare … <this program> --inside <table> <program> …` as `unshare … <this program> --exact passed::tests::makes_a_place` with the words behind it in a variable.
    fn as_the_test(command: Command) -> Command {
        let words: Vec<String> = command.get_args().map(|word| word.to_string_lossy().into_owned()).collect();
        let at = words.iter().position(|word| word == INSIDE).unwrap();
        let mut own = Command::new(command.get_program());
        own.args(&words[..at]).args(["--exact", "passed::tests::makes_a_place", "--nocapture", "--quiet"]);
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
        let scratch = Scratch::new("places");
        let files = ["a/b/one", "a/b/two", "a/c/three", "d/four", "e/f/five", "six", "a/b/g/seven"];
        scratch.commit(&files.map(|path| (path, Some("x"))), "One");
        let tree = Tree::load(&scratch.0).unwrap();
        let of = |reads: &[&str], writes: &[&str]| {
            let set = |all: &[&str]| all.iter().map(ToString::to_string).collect();
            let all = Place { reads: set(reads), writes: set(writes) }.places(&scratch.0, &tree);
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
}
