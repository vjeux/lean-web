//! What a lane's last commits were (spec 006 FR15, DEC-28): how much of its work wrote what its texts say, and how much only measured it. On Jan 2 2027 19 lanes wrote 32 units in an hour, and no number said
//! what they did instead: suites, rows of what others do otherwise, records and links.

use anyhow::{Context as _, Result};
use std::collections::{BTreeMap, BTreeSet};

use crate::commits;
use crate::repo::{self, Repo};
use crate::{examples, layout, units_first};

/// What a commit does, by its files and its message. The first of these that it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    /// It writes what a text says, or says of its sentences what does them: Lean, marks, tables.
    Text,
    /// What a sentence asks for, in front of its Lean.
    Examples,
    /// More theorems than definitions.
    Proof,
    /// It has a line `Repair:`.
    Repair,
    /// What some program does otherwise: a row, a case.
    Row,
    /// It changes nothing but what runs, compares or records.
    Suite,
    /// A reader, a generator, `cargo xtask`.
    Tool,
    /// Specs and pages.
    Page,
}

const ALL: [Kind; 8] =
    [Kind::Text, Kind::Examples, Kind::Proof, Kind::Repair, Kind::Row, Kind::Suite, Kind::Tool, Kind::Page];

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Kind::Text => "text",
            Kind::Examples => "examples",
            Kind::Proof => "proof",
            Kind::Repair => "repair",
            Kind::Row => "row",
            Kind::Suite => "suite",
            Kind::Tool => "tool",
            Kind::Page => "page",
        }
    }

    /// Of a commit with this message that changes these files, and adds so many theorems and definitions.
    fn of(message: &str, files: &[String], [theorems, definitions]: [usize; 2]) -> Kind {
        let is_of_examples = |path: &String| examples::is_of_examples(path) || examples::is_of_calls(path);
        let is_a_row = |path: &String| path == examples::DISAGREEMENTS || examples::is_case(path);
        let is_in = |path: &String, directory: &str| layout::inside(path, directory).is_some();
        if !commits::labelled(message, "Repair:").is_empty() {
            Kind::Repair
        } else if files.iter().any(is_of_examples)
            && files.iter().all(|path| is_of_examples(path) || is_about(path))
        {
            Kind::Examples
        } else if files.iter().any(is_a_row) && files.iter().all(|path| is_a_row(path) || is_about(path)) {
            Kind::Row
        } else if units_first::only_tests(files) {
            Kind::Suite
        } else if theorems > definitions {
            Kind::Proof
        } else if files.iter().any(|path| is_in(path, "lean/") || is_in(path, "spec-data/")) {
            Kind::Text
        } else if files.iter().any(|path| is_in(path, "crates/") || path.starts_with("xtask/")) {
            Kind::Tool
        } else {
            Kind::Page
        }
    }
}

/// What says something about the other files of a commit, and is nothing by itself.
fn is_about(path: &str) -> bool {
    let inside = layout::part(path).1;
    inside.starts_with("specs/") || inside.ends_with(".md") || ["Cargo.lock", "Cargo.toml"].contains(&inside)
}

/// Whether a line of Lean begins a theorem, or something else that has a name.
fn declares(line: &str) -> Option<bool> {
    let mut rest = line.trim_start();
    while let Some(attribute) = rest.strip_prefix("@[") {
        rest = attribute.split_once(']')?.1.trim_start();
    }
    let mut words = rest.split_whitespace();
    let word = words.find(|word| {
        !["private", "protected", "noncomputable", "partial", "scoped", "local"].contains(word)
    })?;
    match word {
        "theorem" => Some(true),
        "def" | "abbrev" | "inductive" | "structure" | "class" | "instance" | "opaque" => Some(false),
        _ => None,
    }
}

/// What a lane has committed in some time: how many of each kind, and when the last was written.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Did {
    kinds: BTreeMap<Kind, usize>,
    last: u64,
}

impl Did {
    /// `6: 3 text, 2 examples, 1 repair; the last 12 min ago`.
    pub fn show(&self, ago: &dyn Fn(u64) -> String) -> String {
        format!("{}; the last {} ago", self.shown(), ago(self.last))
    }

    /// What all lanes together have done, without when.
    pub fn of_all(all: &BTreeMap<String, Did>) -> String {
        let mut kinds: BTreeMap<Kind, usize> = BTreeMap::new();
        for (kind, commits) in all.values().flat_map(|did| &did.kinds) {
            *kinds.entry(*kind).or_default() += commits;
        }
        Did { kinds, last: 0 }.shown()
    }

    #[cfg(test)]
    pub fn made(kinds: &[(Kind, usize)], last: u64) -> Did {
        Did { kinds: kinds.iter().copied().collect(), last }
    }

    fn shown(&self) -> String {
        let all: usize = self.kinds.values().sum();
        let own = ALL.iter().filter_map(|kind| Some(format!("{} {}", self.kinds.get(kind)?, kind.name())));
        let own = own.collect::<Vec<_>>().join(", ");
        if all == 0 { "none".to_string() } else { format!("{all}: {own}") }
    }
}

/// What every lane has committed since a time, on these branches and on main, each commit once: it has another hash where it was brought onto another one. `lane` says whose a branch is, for a commit that
/// says no lane.
pub fn since(
    repo: &Repo,
    time: u64,
    tips: &[(String, String, u64)],
    main: &str,
    lane: &dyn Fn(&str) -> Option<String>,
) -> Result<BTreeMap<String, Did>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let names: BTreeMap<&str, &str> =
        tips.iter().map(|(name, commit, _)| (commit.as_str(), name.as_str())).collect();
    let from: Vec<&str> = tips
        .iter()
        .filter(|(.., own)| *own >= time)
        .map(|(_, commit, _)| commit.as_str())
        .chain([main])
        .collect();
    // Who has brought a commit onto another one has made it later than it was written.
    let since = format!("--since=@{time} +0000");
    let log = |more: &[&str], paths: &[&str]| {
        git(&[&["log", "--no-merges", "--no-renames", "--no-color", &since], more, &from[..], &["--"], paths]
            .concat())
    };
    // The Lean that somebody writes, by commits: how many theorems and how many definitions each adds.
    let mut declared: BTreeMap<String, [usize; 2]> = BTreeMap::new();
    let mut own = String::new();
    for line in
        log(&["--unified=0", "--format=%x01%H"], &[":(glob)**/*.lean", ":(exclude,glob)**/Gen/**"])?.lines()
    {
        if let Some(hash) = line.strip_prefix('\u{1}') {
            own = hash.to_string();
        } else if let Some(is_theorem) = line.strip_prefix('+').and_then(declares) {
            declared.entry(own.clone()).or_default()[usize::from(!is_theorem)] += 1;
        }
    }
    let mut found: BTreeMap<String, Did> = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for entry in log(&["--name-only", "--format=%x01%H%x00%at%x00%S%x00%B%x00"], &[])?.split('\u{1}').skip(1)
    {
        let mut parts = entry.splitn(5, '\0');
        let mut next = || parts.next().context("reading the log");
        let (hash, written, of, message, files) =
            (next()?, next()?.parse::<u64>()?, next()?, next()?, next()?);
        let title = message.lines().next().unwrap_or_default();
        if written < time || !seen.insert((written, title.to_string())) {
            continue;
        }
        let said = commits::labelled(message, "Lane:").into_iter().next();
        let Some(lane) = said.or_else(|| lane(names.get(of)?)) else { continue };
        let files: Vec<String> = files.lines().filter(|path| !path.is_empty()).map(str::to_string).collect();
        if files.is_empty() {
            continue;
        }
        let kind = Kind::of(message, &files, declared.get(hash).copied().unwrap_or_default());
        let did = found.entry(lane).or_default();
        *did.kinds.entry(kind).or_default() += 1;
        did.last = did.last.max(written);
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// spec 006 FR15, DEC-28: what a commit does is known by its files and its message: who repairs something writes nothing new, and who only tests writes nothing at all.
    #[test]
    fn a_commit_is_of_one_kind() {
        let of = |message: &str, files: &[&str], added: [usize; 2]| {
            Kind::of(message, &files.iter().map(ToString::to_string).collect::<Vec<_>>(), added)
        };
        let lean = "subprojects/images/lean/Images/Gif.lean";
        let examples = "subprojects/images/spec-data/gif89a/1990/examples.txt";
        let case = "tests/profiles/gif/late.case";
        for (kind, message, files, added) in [
            (Kind::Text, "Write GIF", &[lean, "subprojects/images/tests/a.rs"][..], [1, 9]),
            (Kind::Text, "Say what asks for nothing", &["spec-data/dom/2026/marks.txt", "docs/a.md"], [0, 0]),
            (Kind::Examples, "What GIF asks for", &[examples, "specs/064-images/spec.md"], [0, 0]),
            (Kind::Examples, "Calls", &["crates/node-source/tests/openssl/pem.cc", "docs/node.md"], [0, 0]),
            (Kind::Proof, "Prove it", &[lean], [3, 1]),
            (Kind::Repair, "Right\n\nRepair: a gave 1; GIF89a, 20 says 2", &[lean, "tests/a.rs"], [0, 1]),
            (Kind::Row, "A browser", &["docs/disagreements.md", case], [0, 0]),
            (
                Kind::Suite,
                "More of it",
                &["subprojects/net/crates/net-tests/src/main.rs", "Cargo.lock"],
                [0, 0],
            ),
            (Kind::Tool, "Read it", &["crates/notation/src/web.rs", "docs/notation.md"], [0, 0]),
            (Kind::Page, "Decide", &["specs/006-milestones-and-lanes/spec.md"], [0, 0]),
        ] {
            assert_eq!(of(message, files, added), kind, "{message}");
        }
        for (line, is) in [
            ("theorem a : 1 = 1 := rfl", Some(true)),
            ("  @[simp] private theorem a : 1 = 1 := rfl", Some(true)),
            ("protected noncomputable def a := 1", Some(false)),
            ("instance : Inhabited A := ⟨a⟩", Some(false)),
            ("  -- a theorem", None),
            ("  exact a", None),
            ("", None),
        ] {
            assert_eq!(declares(line), is, "{line}");
        }
    }

    /// spec 006 FR15, DEC-28: each commit counts once, wherever it was brought, for the lane that it says, or whose branch it is on; and one from before that time does not.
    #[test]
    fn what_a_lane_did_is_counted_once() {
        let scratch = Scratch::new("kinds");
        let repo = &scratch.0;
        let commit = |file: &str, line: &str, message: &str| {
            scratch.commit(&[(file, Some(line))], message);
            scratch.git(&["rev-parse", "HEAD"]).trim().to_string()
        };
        let start = commit("lean/A.lean", "def a := 1", "One\n\nLane: images");
        let text = commit("lean/B.lean", "def b := 1", "Two\n\nLane: images");
        let branch = commit("lean/C.lean", "theorem c : 1 = 1 := rfl", "Three");
        // Onto main comes the second one, under another name.
        scratch.git(&["checkout", "--quiet", "--detach", &start]);
        commit("docs/a.md", "a", "Another\n\nLane: fonts");
        scratch.git(&["cherry-pick", &text]);
        let main = scratch.git(&["rev-parse", "HEAD"]).trim().to_string();
        let tips = [("state/images".to_string(), branch, u64::MAX)];
        let lane = |name: &str| name.strip_prefix("state/").map(str::to_string);
        let all = since(repo, 0, &tips, &main, &lane).unwrap();
        let show = |all: &BTreeMap<String, Did>| -> Vec<String> {
            all.iter().map(|(lane, did)| format!("{lane} {}", did.show(&|_| "1 min".into()))).collect()
        };
        assert_eq!(
            show(&all),
            ["fonts 1: 1 page; the last 1 min ago", "images 3: 2 text, 1 proof; the last 1 min ago"]
        );
        let now = scratch.git(&["log", "-1", "--format=%at"]).trim().parse::<u64>().unwrap();
        assert_eq!(since(repo, now + 1, &tips, &main, &lane).unwrap(), BTreeMap::new());
    }
}
