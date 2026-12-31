//! Steps of a text that no run gets past, and that no text gets more of those that `gen --check` sees (spec 020 FR1). It follows every value through the steps of all texts (`crates/notation/src/flow.rs`) and refuses
//! such a step. What was there when that began is in the text's `stops.txt`, with those whose runs stop there, and this module holds these lists to what the base has: a line is only taken out, or gets fewer names.
//! So nobody writes a step in that he has just made, and a new text has no list at all.
//!
//! A line can become another one by no fault of its text: the operation has another name now, or a rule sees more. Then the coordinator reads the list (`Read-by: coordinator`).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;

use crate::commits::{Commit, is_read_by};
use crate::repo::{self, Repo};
use crate::tree::{Finding, Tree};

/// The name of a list, beside the transcription of its text.
pub const LIST: &str = "stops.txt";

/// Who may put something there.
const COORDINATOR: &str = "coordinator";

/// Whose runs stop at a step: everybody's, or only what these give.
type Who<'a> = Option<BTreeSet<&'a str>>;

/// What a list says: `<algorithm>: stops: <what>` or `<algorithm>: may stop: <what>, from <who>`. By the algorithm and what it can't get past, those whose runs stop there, and the line. One that says neither
/// is by itself.
fn lines(text: &str) -> BTreeMap<(&str, &str), (Who<'_>, &str)> {
    let mut all = BTreeMap::new();
    for line in text.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let may_stop = || {
            let (algorithm, rest) = line.split_once(": may stop: ")?;
            let (what, who) = rest.split_once(", from ")?;
            Some(((algorithm, what), Some(who.split(", ").collect())))
        };
        let stops = line.split_once(": stops: ").map(|about| (about, None));
        let (about, who) = stops.or_else(may_stop).unwrap_or(((line, ""), None));
        all.insert(about, (who, line));
    }
    all
}

/// The list of the same text at the base, which can have been of an earlier version of it: `spec-data/svg2/20261006/stops.txt` for `spec-data/svg2/20271006/stops.txt`.
fn at_the_base<'a>(path: &str, there: &'a [String]) -> Option<&'a String> {
    let text = |path: &str| path.rsplitn(3, '/').nth(2).map(str::to_string);
    there.iter().find(|one| *one == path).or_else(|| there.iter().find(|one| text(one) == text(path)))
}

/// What a branch has written into a list.
pub fn check(repo: &Repo, base: &str, tree: &Tree, commits: &[Commit]) -> Result<Vec<Finding>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let is_a_list = |path: &str| path.starts_with("spec-data/") && path.rsplit('/').next() == Some(LIST);
    let there: Vec<String> = git(&["ls-tree", "-r", "--name-only", base, "spec-data/"])?
        .lines()
        .filter(|path| is_a_list(path))
        .map(str::to_string)
        .collect();
    // They came with this module: before that nobody had one.
    if there.is_empty() && git(&["cat-file", "-e", &format!("{base}:xtask/src/stops.rs")]).is_err() {
        return Ok(Vec::new());
    }
    let mut found = Vec::new();
    for (path, text) in tree.files.iter().filter(|(path, _)| is_a_list(path)) {
        let before = match at_the_base(path, &there) {
            Some(old) => git(&["show", &format!("{base}:{old}")])?,
            None => String::new(),
        };
        let is_read =
            |commit: &Commit| commit.changed.contains(path) && is_read_by(commit, COORDINATOR, path);
        if commits.iter().any(is_read) {
            continue;
        }
        let before = lines(&before);
        for (about, (who, line)) in lines(text) {
            // Fewer runs stop there than before.
            let is_less = |known: &Who<'_>| match (&who, known) {
                (_, None) => true,
                (None, Some(_)) => false,
                (Some(who), Some(known)) => who.is_subset(known),
            };
            if before.get(&about).is_some_and(|(known, _)| is_less(known)) {
                continue;
            }
            let what = format!(
                "“{line}” is new there: repair the step, for a run that gets to it stops (spec 020 FR1). If only its name is another one, the coordinator reads the list (`Read-by: {COORDINATOR}`)"
            );
            found.push(Finding::new(path, 0, what));
        }
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commits;
    use crate::repo::Scratch;

    const OWN: &str = "spec-data/a/2026/stops.txt";
    const OTHER: &str = "spec-data/b/2026/stops.txt";

    /// spec 020 FR1: the list of what stops in a text only gets shorter. A line that is new there is refused, also in the list of a text that had none, or of its next version, unless the coordinator has read
    /// that; one that goes is fine.
    #[test]
    fn a_list_of_what_stops_gets_no_line() {
        let scratch = Scratch::new("stops");
        let repo = &scratch.0;
        let after = |base: &str, changes: &[(&str, Option<&str>)], message: &str| -> Vec<String> {
            scratch.commit(changes, message);
            let commits = commits::since(repo, base).unwrap();
            let found = check(repo, base, &Tree::load(repo).unwrap(), &commits).unwrap();
            scratch.git(&["reset", "--quiet", "--hard", base]);
            found.iter().map(ToString::to_string).collect()
        };
        let two = "# Why\nA: stops: no List: for each\nB: may stop: nothing gives: [[x]], from D, E";
        // The commit that brings the lists brings what checks them.
        let before = scratch.commit(&[("docs/a.md", Some("a"))], "Before");
        let program = ("xtask/src/stops.rs", Some("//! It"));
        assert_eq!(after(&before, &[(OWN, Some(two)), program], "They begin"), [""; 0]);
        let base = scratch.commit(&[(OWN, Some(two)), program], "They are there");
        assert_eq!(after(&base, &[(OWN, Some("A: stops: no List: for each"))], "B is repaired"), [""; 0]);
        let fewer = "A: may stop: no List: for each, from F\nB: may stop: nothing gives: [[x]], from E";
        assert_eq!(after(&base, &[(OWN, Some(fewer))], "What D gives, and all but F"), [""; 0]);
        assert_eq!(after(&base, &[(OWN, None)], "Both are"), [""; 0]);
        assert_eq!(after(&base, &[(OWN, Some(&two.replace("Why", "Because")))], "Its first line"), [""; 0]);
        let is_one = |found: Vec<String>, path: &str| {
            assert!(found.len() == 1 && found[0].starts_with(path), "{found:?}");
        };
        is_one(after(&base, &[(OWN, Some(&format!("{two}, F")))], "What F gives stops now, too"), OWN);
        is_one(
            after(
                &base,
                &[(OWN, Some(&two.replace("may stop", "stops").replace(", from D, E", "")))],
                "All do",
            ),
            OWN,
        );
        let three = format!("{two}\nC: stops: an alias without a value: x");
        is_one(after(&base, &[(OWN, Some(&three))], "C"), OWN);
        is_one(
            after(&base, &[(OTHER, Some("C: stops: no List: an item"))], "A text that had no list"),
            OTHER,
        );
        let next = "spec-data/a/2027/stops.txt";
        is_one(after(&base, &[(OWN, None), (next, Some(&three))], "Its next version"), next);
        assert_eq!(after(&base, &[(OWN, None), (next, Some(two))], "Its next version"), [""; 0]);
        // Somebody else has read it, or the coordinator another file.
        is_one(after(&base, &[(OWN, Some(&three))], "C\n\nRead-by: images"), OWN);
        is_one(after(&base, &[(OWN, Some(&three))], "C\n\nRead-by: images; coordinator: docs/"), OWN);
        assert_eq!(after(&base, &[(OWN, Some(&three))], "C\n\nRead-by: coordinator"), [""; 0]);
    }
}
