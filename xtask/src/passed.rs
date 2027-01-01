//! What has passed in a landing on this machine, by all that decides it (spec 004 FR10). A lot that fails at one step is checked again without the change that broke it, and every other step would say
//! once more what it said minutes before: of twelve landings in two hours four failed on Jan 1 2027.
//!
//! A step that is in the record under the same number is not run again, and the landing says so, with the commit and the time at which it passed. What its number has is all that it can open of the
//! checkout: it runs where everything else is there and closed (`places`), so that it fails when it reads something that the number does not have, and is never taken for one that would say the same.
//! Only what passes is kept, and a cycle takes nothing from here. Where the system gives no such place, the step runs as always, and nothing is kept of it.
//!
//! Of this program the number has the crate `places`, which makes the place and reads how the step ended, and nothing else: what it is told is in its call, which the number has word for word, and what only chooses, plans or prints does not
//! decide how it ends. On Jan 1 2027 it had every module that one of two used, however indirectly, which were 68 of 77, and a change of any tool ran every suite again.

use std::collections::{BTreeMap, BTreeSet};
use std::os::unix::fs::MetadataExt as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context as _, Result, ensure};
use places::Place;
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
    /// All that decides how a step ends that this call starts: its words, what it can open, what makes its place and reads its end, and the programs that it finds on the machine, each with its name. None where nobody knows one: an input has
    /// no hash beside it.
    pub fn parts(&self, repo: &Repo, tree: &Tree, call: &Command) -> Result<Option<Parts>> {
        let mut parts = Parts::default();
        parts.add("its call", words_of(call));
        parts.add("where it writes", self.writes.iter().map(String::as_str).collect::<Vec<_>>().join("\n"));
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
        parts.add("its place", reach::number_of(tree, PLACES)?);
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

/// The crate that makes the place of a step and reads how it ended.
pub const PLACES: &str = "places";

/// What is another one each time and decides nothing of how a suite ends: the commit that its log names, how many runners go at once, and how much memory these may take together.
const OF_EACH_TIME: [&str; 3] = ["--origin", "--jobs", "--together"];

/// The words of a call and what is set for it, but for what is another one each time.
fn words_of(call: &Command) -> String {
    let mut words = vec![call.get_program().to_string_lossy().into_owned()];
    let mut args = call.get_args().map(|arg| arg.to_string_lossy().into_owned());
    while let Some(word) = args.next() {
        if OF_EACH_TIME.contains(&word.as_str()) {
            args.next();
        } else {
            words.push(word);
        }
    }
    let set = call.get_envs().filter_map(|(name, value)| Some((name, value?)));
    words.extend(set.map(|(name, value)| format!("{}={}", name.display(), value.display())));
    words.join("\n")
}

/// What a step finds of a machine, by what each says of itself: the compilers that some crates call, the system, and the variables by which they are another one.
fn of_the_machine() -> String {
    let says = |program: &str| repo::output(Command::new(program).arg("--version")).unwrap_or_default();
    let variables = ["CC", "CXX", "CARGO", "LEAN_WEB_COUNTS", "LEAN_WEB_WEBKIT_LIBRARIES"]
        .map(|name| (name, std::env::var_os(name)));
    let system = std::fs::read_to_string("/proc/sys/kernel/osrelease").unwrap_or_default();
    format!("{variables:?}\n{system}{}{}{}", says("cc"), says("c++"), says("rustc"))
}

/// A number for a file by its bytes, such as a program, whatever it was built from.
fn of_a_file(path: &Path) -> Result<String> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    Ok(format!("{} {}", fetch::sha256(&bytes), std::fs::metadata(path)?.mode() & 0o111))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout;
    use crate::repo::Scratch;

    /// spec 004 FR10: a suite runs again for another word of its call, another file that it can open, and another `places`, and not for another tool: nor for the commit that its log names, or the runners and the memory of this time.
    #[test]
    fn a_suite_runs_again_for_what_decides_it_only() {
        let lock =
            "[[package]]\nname = \"places\"\n[[package]]\nname = \"xtask\"\ndependencies = [\"places\"]\n";
        let files = [
            ("Cargo.lock", lock),
            ("Cargo.toml", "[workspace]"),
            ("crates/places/Cargo.toml", "[package]\nname = \"places\"\n"),
            ("crates/places/src/lib.rs", ""),
            ("xtask/Cargo.toml", "[package]\nname = \"xtask\"\n"),
            ("xtask/src/own_suites.rs", ""),
            ("xtask/src/same.rs", ""),
            ("tests/json/one.txt", "1"),
            ("tests/node/two.txt", "2"),
        ];
        let scratch = Scratch::new("decides");
        let reads = ["tests/json/".to_string()].into();
        let number = |changed: &str, words: &str| {
            let files = files.map(|(path, text)| {
                (path, if path == changed { format!("{text} ") } else { text.to_string() })
            });
            let tree = Tree::of(&files.each_ref().map(|(path, text)| (*path, text.as_str())));
            let mut call = Command::new("json-tests");
            call.args(words.split(' '));
            let opens = Opens { reads: BTreeSet::clone(&reads), ..Opens::default() };
            opens.parts(&scratch.0, &tree, &call).unwrap().unwrap().number()
        };
        let words = "parser --origin abc --seconds 60 --jobs 48 --together 90000";
        let before = number("", words);
        for path in ["xtask/src/own_suites.rs", "xtask/src/same.rs", "xtask/Cargo.toml", "tests/node/two.txt"]
        {
            assert_eq!(number(path, words), before, "{path}");
        }
        for path in ["crates/places/src/lib.rs", "tests/json/one.txt"] {
            assert_ne!(number(path, words), before, "{path}");
        }
        assert_eq!(number("", "parser --origin def --seconds 60 --jobs 8 --together 7"), before);
        assert_ne!(number("", "parser --origin abc --seconds 30 --jobs 48 --together 90000"), before);
        assert_ne!(number("", "parser --origin abc --seconds 60 --jobs 48 --together 90000 slice"), before);
    }

    /// spec 004 FR10: what makes the place of a suite and reads how it ended uses none of our crates, so that no change of one runs all suites again.
    #[test]
    fn what_runs_a_suite_uses_nothing_of_ours() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let ours = layout::all_crates(&tree).unwrap().into_iter().map(|own| own.name);
        let used = |name: &String| reach::is_built_from(&tree, PLACES, name).unwrap();
        assert_eq!(ours.chain([reach::TOOLS.to_string()]).filter(used).collect::<Vec<_>>(), [PLACES]);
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
        let before = parts(&[("its place", "1"), ("tests/profiles/png/a.case", "a"), ("the machine", "m")]);
        assert_eq!(why_again(repo, "images/png", &before.each()), None);
        keep(repo, "images/png", &before.number(), "abc", "3 runs", before.each()).unwrap();
        let now = parts(&[("its place", "2"), ("tests/profiles/png/b.case", "b"), ("the machine", "m")]);
        let said = why_again(repo, "images/png", &now.each()).unwrap();
        assert!(said.starts_with("images/png runs again: since it passed at abc ("), "{said}");
        assert!(
            said.ends_with(
                "other: its place; new: tests/profiles/png/b.case; gone: tests/profiles/png/a.case"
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
}
