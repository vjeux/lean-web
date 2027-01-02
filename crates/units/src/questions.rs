//! What the repository answers to the questions of the readers (`asked`), each as a number (spec 004 FR25, spec 002 FR10). `cargo xtask coverage` takes what a reader has said of its texts again as long as each of
//! its questions has the number that it had then, and starts the reader when one has another. What is not there has a number too.
//!
//! A number is made of all that an answer can say, or of more: `about <text>` has every comment that names the text, where it stands, and the Lean beside it. More only means that a reader is asked again.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, PoisonError};

use anyhow::{Context as _, Result};
use processors::in_parallel;

use crate::marks::Declared;
use crate::scope::{self, Scope};
use crate::tree::{Tree, entries, modules_below, text};

/// The repository, read once for all questions.
pub struct Questions {
    root: PathBuf,
    tree: Tree,
    /// The number of all that the repository says of each text.
    about: BTreeMap<String, u64>,
    scope: Scope,
    /// What the declarations with a name say, in all modules that have one.
    lean: BTreeMap<String, BTreeSet<String>>,
    files: Mutex<BTreeMap<String, u64>>,
}

impl Questions {
    /// Of the repository with this root.
    pub fn of(root: &Path) -> Result<Questions> {
        let (tree, lean) = std::thread::scope(|scope| {
            let lean = scope.spawn(|| declared(root));
            (Tree::read(root), lean.join().expect("no thread panicked"))
        });
        let (tree, lean) = (tree?, lean?);
        let (about, scope) = (tree.numbers()?, scope::of_a_tree(root)?);
        Ok(Questions { root: root.to_path_buf(), tree, about, scope, lean, files: Mutex::default() })
    }

    /// A number for what the repository answers to a question; none for one that nobody answers here, such as those about inputs, or one of a reader that is newer than this.
    pub fn number(&self, question: &str) -> Result<Option<u64>> {
        let Some((kind, about)) = question.split_once(' ') else { return Ok(None) };
        Ok(Some(match kind {
            "file" => self.of_a_file(about)?,
            "there" => u64::from(asked::known::is_file(self.root.join(about))),
            "list" => {
                let there = asked::known::entries(self.root.join(about)).ok();
                let names = there
                    .map(|all| all.iter().map(|path| format!("{:?}", path.file_name())).collect::<Vec<_>>());
                asked::number_of(names.unwrap_or_else(|| vec!["nothing is there".into()]))
            }
            // Nobody says anything of it.
            "about" => self.about.get(about).copied().unwrap_or_default(),
            "erratum" => {
                let number = about.parse().with_context(|| format!("no number of an erratum: {about}"))?;
                asked::number_of(self.tree.told_of_erratum(number).map(|told| format!("{told:?}")))
            }
            "scope" => asked::number_of(self.scope.of_text(about).iter().map(|line| format!("{line:?}"))),
            "lean" => asked::number_of(self.lean.get(about).into_iter().flatten()),
            _ => return Ok(None),
        }))
    }

    fn of_a_file(&self, path: &str) -> Result<u64> {
        let known = || self.files.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(number) = known().get(path) {
            return Ok(*number);
        }
        let place = self.root.join(path);
        let number = if asked::known::is_file(&place) { asked::number_of([text(&place)?]) } else { 0 };
        known().insert(path.to_string(), number);
        Ok(number)
    }
}

/// What every declaration of the project says, by its name: generated ones too, for some readers take those of their own text.
fn declared(root: &Path) -> Result<BTreeMap<String, BTreeSet<String>>> {
    let mut projects = vec![root.to_path_buf()];
    if asked::known::is_dir(root.join("subprojects")) {
        projects.extend(entries(&root.join("subprojects"))?);
    }
    let mut modules = Vec::new();
    for own in projects.iter().map(|own| own.join("lean")) {
        if asked::known::is_dir(&own) {
            modules_below(&own, &mut modules)?;
        }
    }
    let mut all: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    // Whether a program has written it is a part of the answer: what it makes of a text is held to that.
    let read =
        |path: &PathBuf| anyhow::Ok((path.iter().any(|part| part == "Gen"), Declared::of(&text(path)?)));
    for own in in_parallel(&modules, read) {
        let (is_generated, own) = own?;
        let said = |said: String| if is_generated { format!("generated\n{said}") } else { said };
        for one in own {
            all.entry(one.name).or_default().insert(said(one.said));
        }
    }
    Ok(all)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A repository in a directory of its own.
    struct Project(PathBuf);

    impl Project {
        fn new(name: &str) -> Project {
            let own =
                Project(std::env::temp_dir().join(format!("units-questions-{name}-{}", std::process::id())));
            for (path, text) in [
                (
                    "lean/Box/Lid.lean",
                    "namespace Box\n\n/-- A lid is \"blue as the sea\" (RFC 9000, 3). -/\ndef lid := 1\n\ndef key := 2\n\nend Box\n",
                ),
                (
                    "subprojects/shapes/lean/Shapes/Round.lean",
                    "/-- RFC 9001, 2, erratum 17. -/\ndef Box.round := 3\n",
                ),
                (
                    "subprojects/shapes/spec-data/scope.txt",
                    "rfc9000 without 5: only a server or an intermediary does it\n",
                ),
                ("spec-data/rfc9000/1/marks.txt", "# none\n"),
                ("docs/open-points.md", "# Points\n\n- How long: RFC 9001 §4 does not say.\n"),
                ("specs/001-boxes/spec.md", "# Boxes\n\n### DEC-1 — What is left out\n\nRFC 9000, 7.\n"),
            ] {
                own.write(path, text);
            }
            own
        }

        fn write(&self, path: &str, text: &str) {
            let path = self.0.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }

        fn change(&self, path: &str, from: &str, to: &str) {
            let text = std::fs::read_to_string(self.0.join(path)).unwrap();
            assert!(text.contains(from), "{path}");
            self.write(path, &text.replace(from, to));
        }

        fn numbers(&self) -> Vec<(&'static str, u64)> {
            let all = Questions::of(&self.0).unwrap();
            QUESTIONS.map(|question| (question, all.number(question).unwrap().unwrap())).to_vec()
        }

        /// Which questions have another number when something is another one, which is put back then.
        fn others(&self, path: &str, from: &str, to: &str) -> Vec<&'static str> {
            let before = self.numbers();
            self.change(path, from, to);
            let now = self.numbers();
            self.change(path, to, from);
            assert_eq!(self.numbers(), before, "{path}");
            before.into_iter().zip(now).filter(|(old, new)| old != new).map(|(old, _)| old.0).collect()
        }
    }

    impl Drop for Project {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    const QUESTIONS: [&str; 14] = [
        "about rfc9000",
        "about rfc9001",
        "about rfc9002",
        "erratum 17",
        "erratum 18",
        "scope rfc9000",
        "scope rfc9001",
        "lean Box.lid",
        "lean Box.key",
        "lean Box.new",
        "file docs/open-points.md",
        "there docs/spec-issues/lids.md",
        "file docs/spec-issues/lids.md",
        "list docs/spec-issues",
    ];

    /// spec 004 FR25, spec 002 FR10: a question has another number when what the repository answers to it is another one, and no other question has one then: what is said of a text and where, the Lean beside
    /// that, a declaration, a file; and what was not there and is now.
    #[test]
    fn a_question_has_the_number_of_its_answer() {
        let own = Project::new("one");
        // Another machine has it elsewhere.
        assert_eq!(own.numbers(), Project::new("another-place").numbers());
        let lid = "lean/Box/Lid.lean";
        // The Lean beside a comment is about the text that this names.
        assert_eq!(own.others(lid, "def lid := 1", "def lid := 4"), ["about rfc9000", "lean Box.lid"]);
        assert_eq!(own.others(lid, "def key := 2", "def key := 5"), ["lean Box.key"]);
        assert_eq!(own.others(lid, "blue as the sea", "green as the sea"), ["about rfc9000", "lean Box.lid"]);
        // It stands in another place.
        assert_eq!(own.others(lid, "namespace Box\n", "namespace Box\n\n"), ["about rfc9000"]);
        assert_eq!(own.others(lid, "def key := 2", "def key := 2\n\ndef new := 3"), ["lean Box.new"]);
        let round = "subprojects/shapes/lean/Shapes/Round.lean";
        assert_eq!(own.others(round, "Box.round := 3", "Box.round := 6"), ["about rfc9001"]);
        assert_eq!(
            own.others(round, "erratum 17", "erratum 18"),
            ["about rfc9001", "erratum 17", "erratum 18"]
        );
        // A second one with the same name makes another answer of it.
        assert_eq!(own.others(round, "def Box.round", "def Box.key"), ["about rfc9001", "lean Box.key"]);
        let scope = "subprojects/shapes/spec-data/scope.txt";
        assert_eq!(own.others(scope, "without 5", "without 6"), ["scope rfc9000"]);
        let points = "docs/open-points.md";
        assert_eq!(own.others(points, "§4", "§3"), ["about rfc9001", "file docs/open-points.md"]);
        assert_eq!(own.others(points, "How long", "How wide"), ["file docs/open-points.md"]);
        let spec = "specs/001-boxes/spec.md";
        assert_eq!(own.others(spec, "RFC 9000, 7", "RFC 9000, 8"), ["about rfc9000"]);
        let before = own.numbers();
        own.write("docs/spec-issues/lids.md", "");
        let now = own.numbers();
        let others: Vec<_> = before.iter().zip(&now).filter(|(old, new)| old != new).collect();
        assert_eq!(others.len(), 3, "{others:?}");
        let all = Questions::of(&own.0).unwrap();
        assert_eq!((all.number("pin rfc9000").unwrap(), all.number("pins").unwrap()), (None, None));
        assert!(all.number("whose rfc9000").unwrap().is_none() && all.number("erratum x").is_err());
    }
}
