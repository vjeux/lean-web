//! The Lean that was made from the source of a program and goes out again (spec 006 DEC-22). Where a standard describes what a program does, Lean comes from the standard, and the program runs beside it; some
//! thousands of functions had been made from FreeType, Skia and Node's libraries before that was said. They go out group by group, each when the Lean from the standard gives the same, so for some days both
//! are there. `xtask/going.toml` has where they are, so that everybody sees how much is left, and that nothing comes to them: a module is new below such a place, or a place is new in the list, only by a commit
//! that the coordinator has read. A place without a module goes out of the list.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context as _, Result, ensure};
use conformance::grouped;
use serde::Deserialize;

use crate::commits::{Commit, is_read_by};
use crate::modules::Module;
use crate::repo::{self, Repo};
use crate::tree::{Finding, Tree};
use crate::{layout, lean};

/// The list.
pub const LIST: &str = "xtask/going.toml";

/// Who may put something there.
const COORDINATOR: &str = "coordinator";

/// The places, each by the beginning of its modules' names: `Fonts.FreeType` is that module and all below it.
#[derive(Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(transparent)]
struct List(BTreeMap<String, Going>);

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct Going {
    /// The program whose source they were made from, with its version.
    program: String,
    /// What takes their place: the standard, or why nothing does.
    why: String,
    since: String,
    lane: String,
}

impl List {
    fn read(text: &str) -> Result<List> {
        let list: List = toml::from_str(text)?;
        for (place, own) in &list.0 {
            let Going { program, why, since, lane } = own;
            let is_said = [program, why, since, lane].iter().all(|text| !text.trim().is_empty());
            ensure!(is_said, "`{place}` does not say its program, why it goes, since when, or whose it is");
        }
        Ok(list)
    }

    fn of(tree: &Tree) -> Result<List> {
        let text = tree.files.get(LIST).map_or("", String::as_str);
        List::read(text).with_context(|| format!("reading {LIST}"))
    }

    /// The place that a module is in; of two the one that says more of its name.
    fn place_of(&self, module: &str) -> Option<&str> {
        let is_in = |place: &&String| {
            module.strip_prefix(place.as_str()).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        };
        self.0.keys().filter(is_in).max_by_key(|place| place.len()).map(String::as_str)
    }
}

/// The modules of a tree with their texts.
fn modules(tree: &Tree) -> impl Iterator<Item = Module> {
    let own = tree.under("", ".lean").filter(|(path, _)| layout::inside(path, "lean/").is_some());
    own.map(|(path, text)| Module::new(path, text))
}

/// What is wrong with the list, and with what a branch has done to it and to the modules that are in it.
pub fn check(repo: &Repo, base: &str, tree: &Tree, commits: &[Commit]) -> Result<Vec<Finding>> {
    let list = List::of(tree)?;
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let before = match git(&["show", &format!("{base}:{LIST}")]) {
        Ok(text) => List::read(&text).with_context(|| format!("reading {LIST} at {base}"))?,
        // Nobody had one.
        Err(_) => List::default(),
    };
    let there = git(&["ls-tree", "-r", "--name-only", base])?;
    let there: BTreeSet<&str> = there.lines().collect();
    Ok(wrong(&list, &before, &modules(tree).collect::<Vec<_>>(), &there, commits))
}

fn wrong(
    list: &List,
    before: &List,
    modules: &[Module],
    there: &BTreeSet<&str>,
    commits: &[Commit],
) -> Vec<Finding> {
    let mut found = Vec::new();
    // The coordinator has read the commit that brings it.
    let is_read = |path: &str| {
        let is_it = |commit: &&Commit| {
            commit.changed.iter().any(|own| own == path) && is_read_by(commit, COORDINATOR, path)
        };
        commits.iter().any(|commit| is_it(&commit))
    };
    for place in list.0.keys() {
        if !modules.iter().any(|module| list.place_of(&module.name) == Some(place)) {
            found.push(Finding::new(LIST, 0, format!("nothing is left of {place}: take its line out")));
        } else if before.place_of(place).is_none() && !is_read(LIST) {
            let what = format!(
                "{place} is new there: a program's source is a text only for what no standard describes (spec 006 DEC-22), and the coordinator reads what is put here (`Read-by: {COORDINATOR}`)"
            );
            found.push(Finding::new(LIST, 0, what));
        }
    }
    for module in modules {
        // One that was there under another name is new as well: these stand still until they go.
        if let Some(place) = before.place_of(&module.name).filter(|_| !there.contains(module.path.as_str()))
            && !is_read(&module.path)
        {
            let what = format!(
                "is new below {place}, whose modules go out ({LIST}, spec 006 DEC-22): write it from the standard, at another place"
            );
            found.push(Finding::new(&module.path, 0, what));
        }
    }
    for place in before.0.keys() {
        let is_out = |module: &&Module| {
            before.place_of(&module.name) == Some(place) && list.place_of(&module.name).is_none()
        };
        let left = modules.iter().filter(is_out).count();
        if left > 0 && !is_read(LIST) {
            let what = format!("{left} modules of {place} are there, and it has them no more");
            found.push(Finding::new(LIST, 0, what));
        }
    }
    found
}

/// How much is still to go, for who follows the work: one line for all, and one for each program.
pub fn left(tree: &Tree) -> Result<String> {
    let list = List::of(tree)?;
    // How many modules, lines and definitions each program has, and the lanes that they are with.
    let mut of_each: BTreeMap<&str, ([usize; 3], BTreeSet<&str>)> = BTreeMap::new();
    for module in modules(tree) {
        let Some(own) = list.place_of(&module.name).and_then(|place| list.0.get(place)) else { continue };
        let numbers = [1, module.text.lines().count(), lean::declarations(&module.text).len()];
        let (all, lanes) = of_each.entry(&own.program).or_default();
        all.iter_mut().zip(numbers).for_each(|(all, more)| *all += more);
        lanes.insert(&own.lane);
    }
    if of_each.is_empty() {
        return Ok(String::new());
    }
    let show = |[modules, lines, definitions]: [usize; 3]| {
        format!(
            "{} modules, {} lines, {} definitions",
            grouped(modules),
            grouped(lines),
            grouped(definitions)
        )
    };
    let mut all = [0; 3];
    of_each.values().for_each(|(own, _)| all.iter_mut().zip(own).for_each(|(all, more)| *all += more));
    let mut out = format!(
        "Made from a program's source, and still to go out for what a standard says (`{LIST}`, spec 006 DEC-22): {}",
        show(all)
    );
    for (program, (numbers, lanes)) in of_each {
        let lanes = lanes.into_iter().collect::<Vec<_>>().join(", ");
        write!(out, "\n- {program}: {} ({lanes})", show(numbers))?;
    }
    Ok(out + "\n")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commits;
    use crate::repo::Scratch;

    const FREETYPE: &str = "[\"Fonts.FreeType\"]\nprogram = \"FreeType 2.15.0\"\nwhy = \"OpenType's glyf table says it\"\nsince = \"Dec 31 2026\"\nlane = \"fonts\"\n";
    const SKIA: &str =
        "[\"Fonts.Skia\"]\nprogram = \"Skia m159\"\nwhy = \"x\"\nsince = \"Dec 31 2026\"\nlane = \"fonts\"\n";

    /// spec 006 FR13, DEC-22: nothing comes to the Lean that goes out: a module that is new there is refused, also one that was only given another name, and so is a new place in the list, unless the coordinator has
    /// read the commit. What goes is fine, and a place without a module goes out of the list.
    #[test]
    fn what_goes_out_gets_nothing_new() {
        let scratch = Scratch::new("going");
        let repo = &scratch.0;
        let one = "subprojects/fonts/lean/Fonts/FreeType/One.lean";
        let base = scratch.commit(
            &[
                (LIST, Some(FREETYPE)),
                (one, Some("def a := 1\n")),
                ("subprojects/fonts/lean/Fonts/Cmap.lean", Some("")),
            ],
            "One",
        );
        // What a commit on that one is told, and then nothing of it is left.
        let after = |changes: &[(&str, Option<&str>)], message: &str| -> Vec<String> {
            scratch.commit(changes, message);
            let commits = commits::since(repo, &base).unwrap();
            let found = check(repo, &base, &Tree::load(repo).unwrap(), &commits).unwrap();
            scratch.git(&["reset", "--quiet", "--hard", &base]);
            found.iter().map(ToString::to_string).collect()
        };
        let is_one = |found: Vec<String>, says: &str| {
            assert!(found.len() == 1 && found[0].contains(says), "{says}: {found:?}");
        };
        let two = ("subprojects/fonts/lean/Fonts/FreeType/Two.lean", Some("def b := 1\n"));
        let beside = ("subprojects/fonts/lean/Fonts/FreeTypes.lean", Some(""));
        let skia = [
            ("subprojects/fonts/lean/Fonts/Skia/A.lean", Some("")),
            (LIST, Some(&*[FREETYPE, SKIA].concat())),
        ]
        .map(|(path, text)| (path, text.map(str::to_string)));
        let skia: Vec<(&str, Option<&str>)> =
            skia.iter().map(|(path, text)| (*path, text.as_deref())).collect();
        assert_eq!(
            after(&[beside, (one, Some("def a := 2\n"))], "Beside it, and another line in it"),
            [""; 0]
        );
        is_one(after(&[two], "Two"), "FreeType/Two.lean: is new below Fonts.FreeType");
        is_one(
            after(&[(one, None), two], "Two\n\nRead-by: coordinators-friend"),
            "is new below Fonts.FreeType",
        );
        assert_eq!(
            after(&[two], "Two\n\nRead-by: fonts: docs/; coordinator: subprojects/fonts/lean/"),
            [""; 0]
        );
        // It has to have read this file: another part of the commit says nothing of it.
        let others = "Two\n\nRead-by: fonts: subprojects/; coordinator: docs/";
        is_one(after(&[two, ("docs/a.md", Some("a"))], others), "is new below Fonts.FreeType");
        is_one(after(&skia, "Skia"), "Fonts.Skia is new there");
        is_one(after(&skia, "Skia\n\nRead-by: fonts; coordinator: subprojects/"), "Fonts.Skia is new there");
        assert_eq!(after(&skia, "Skia\n\nRead-by: coordinator"), [""; 0]);
        // They go, and their line with the last one.
        is_one(after(&[(one, None)], "Gone"), "nothing is left of Fonts.FreeType");
        assert_eq!(after(&[(one, None), (LIST, None)], "Gone"), [""; 0]);
        is_one(after(&[(LIST, None)], "Forgotten"), "1 modules of Fonts.FreeType are there");
        // One place in two is no new one.
        let split = FREETYPE.replace("Fonts.FreeType", "Fonts.FreeType.One");
        assert_eq!(after(&[(LIST, Some(&split))], "Narrower"), [""; 0]);
        for wrong in [FREETYPE.replace("fonts\"", "\""), FREETYPE.replace("why", "for")] {
            assert!(List::read(&wrong).is_err(), "{wrong}");
        }
    }

    /// spec 006 FR13, DEC-22: whoever follows the work sees how much of it is left, by the program.
    #[test]
    fn what_is_to_go_is_counted() {
        let list =
            [FREETYPE, SKIA, &SKIA.replace("Fonts.Skia", "Raster.Skia").replace("fonts", "raster-images")]
                .concat();
        let tree = |list: &str| {
            Tree::of(&[
                (LIST, list),
                ("subprojects/fonts/lean/Fonts/FreeType.lean", "import Fonts.FreeType.One\n"),
                ("subprojects/fonts/lean/Fonts/FreeType/One.lean", "def a := 1\ntheorem b : a = 1 := rfl\n"),
                ("subprojects/fonts/lean/Fonts/Skia/A.lean", "def c := 1\n"),
                ("subprojects/raster/lean/Raster/Skia/A.lean", "def d := 1\n"),
                ("subprojects/raster/lean/Raster/A.lean", "def e := 1\n"),
            ])
        };
        let said = left(&tree(&list)).unwrap();
        let lines: Vec<&str> = said.lines().collect();
        assert!(lines[0].ends_with("spec 006 DEC-22): 4 modules, 5 lines, 4 definitions"), "{said}");
        assert_eq!(
            lines[1..],
            [
                "- FreeType 2.15.0: 2 modules, 3 lines, 2 definitions (fonts)",
                "- Skia m159: 2 modules, 2 lines, 2 definitions (fonts, raster-images)"
            ]
        );
        assert_eq!(left(&tree("")).unwrap(), "");
    }
}
