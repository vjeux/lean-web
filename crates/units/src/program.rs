//! What a reader of texts is asked, `<package> <command> --input <text>=<directory> …` at the root of the repository, the same for each reader:
//!
//! - `coverage`: a line of JSON for every unit of these texts, one for the files of each that were read, and for each that has a file of rules
//!   one with all that is wrong with it and with the comments that name them (spec 004 FR25);
//! - `rules <text>`: the file of the rules of a text whose words may not be here (`rules`);
//! - `sentences <text>`: each part of the text with its name, by which a mark calls it (`marked`);
//! - `left-out <text>`: the sentences that bind and stand in a section that does not count (`scope`), each with why;
//! - `list <text>`: the same with its kind, what it waits for and its mark, for who marks many at once;
//! - `marks <text> <file>`: the file of the marks of a text, with those of a file that somebody has written;
//! - `readings <text>`: the file of the readings of a text without those of what no mark and no comment accounts for any more;
//! - `sign <text> <lane> [<unit> …] [--but <unit> …]`: the file of the readings of a text when a lane has read these marks, and what comments account for;
//! - `show <text> [<unit> …]`: these units and those below them, with each rule beside the comments that name it, and with the marks and the Lean
//!   that they name, for who holds these to the text; without a name, all that have a mark which nobody else has read.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write as _;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

use crate::marked::{self, Own};
use crate::quoted;
use crate::rules::{self, Other, Rules};
use crate::scope;
use crate::sentences::Passage;
use crate::tree::Tree;
use crate::unit::{Inputs, Unit, cited_line, inputs, read_line, wrong_line};

/// A unit with what it says.
#[derive(Default)]
pub struct Said {
    pub unit: Unit,
    /// The name by which comments cite it, `5.1.7`.
    pub section: String,
    pub passage: Passage,
    /// Its heading, where that has words of its own.
    pub title: String,
    /// Where something cites the section, `<path>:<line>`, so that what nobody can quote of it is done; and where something names a correction.
    pub by: BTreeSet<String>,
    /// What each part of the passage refers to, as `Unit::uses` has it.
    pub uses: Vec<BTreeSet<String>>,
    /// The parts that the text's own reader has, by their places from 1: a program that is made of the text has them, and they are done without a mark.
    pub read: BTreeSet<usize>,
}

/// What is read of one file.
pub struct Counted {
    /// The name of its input.
    pub text: String,
    /// The one that comments cite it by.
    pub cited: String,
    /// The path of the file in the input.
    pub file: String,
    pub units: Vec<Said>,
}

/// By the text and the unit the comments that cite its section, for files that they call by another name than the text has: `#5176` is one of the two of `cff`, and only its reader knows that.
fn cited_by_another_name(all: &[Counted]) -> BTreeMap<&str, BTreeMap<String, Vec<String>>> {
    let mut found: BTreeMap<&str, BTreeMap<String, Vec<String>>> = BTreeMap::new();
    for own in all {
        let of_text = found.entry(&own.text).or_default();
        for said in own.units.iter().filter(|said| own.cited != own.text && !said.by.is_empty()) {
            of_text.insert(said.unit.unit.clone(), said.by.iter().cloned().collect());
        }
    }
    found
}

/// Does what a reader is asked. `read` takes the inputs and what the repository says of texts.
pub fn run(
    package: &str,
    arguments: &[String],
    read: impl Fn(&Inputs, &Tree) -> Result<Vec<Counted>>,
) -> Result<()> {
    let root = Path::new(".");
    let (inputs, others) = inputs(arguments)?;
    let others: Vec<&str> = others.iter().map(String::as_str).collect();
    let mut out = std::io::stdout().lock();
    match others[..] {
        ["coverage"] => {
            let tree = Tree::read(root)?;
            let mut all = read(&inputs, &tree)?;
            let texts: BTreeSet<&str> = all.iter().map(|own| own.text.as_str()).collect();
            let texts: Vec<&str> = texts.into_iter().collect();
            let of_each = processors::in_parallel(&texts, |text| -> Result<_> {
                let version = version(&inputs, text)?;
                let is_marked = tree.directory_of_marks(text, version).is_some();
                // Also when nothing is wrong: `coverage` refuses a file of rules of which nobody says that it was held to its text.
                let is_held = is_marked || tree.files_of_rules(text).is_some();
                let mut wrong = if is_held { wrong(&tree, text, version, &all)? } else { vec![] };
                let (parts, of_marks) =
                    marked::parts_of(root, &tree, (text, version), &all, &Own::default())?;
                wrong.extend(of_marks);
                let own: Vec<&Counted> = all.iter().filter(|own| own.text == *text).collect();
                let quoted = quoted::wrong(&own, &tree);
                let is_held = is_held || !quoted.is_empty();
                wrong.extend(quoted);
                Ok((is_held.then(|| wrong_line(text, &wrong)), parts))
            });
            let mut parts = Vec::new();
            for one in of_each {
                let (line, own) = one?;
                if let Some(line) = line {
                    writeln!(out, "{line}")?;
                }
                parts.extend(own);
            }
            marked::put(&mut all, parts);
            let mut files: BTreeMap<&str, BTreeMap<String, usize>> = BTreeMap::new();
            for own in &all {
                files.entry(&own.text).or_default().insert(own.file.clone(), own.units.len());
            }
            for (text, files) in files {
                writeln!(out, "{}", read_line(text, &files))?;
            }
            for (text, cited) in cited_by_another_name(&all) {
                writeln!(out, "{}", cited_line(text, &cited))?;
            }
            for own in all.iter().flat_map(|own| &own.units) {
                writeln!(out, "{}", own.unit.line()?)?;
            }
        }
        ["rules", text] => {
            let all = read(&inputs, &Tree::read(root)?)?;
            write!(out, "{}", rules_of(text, &all)?.write(text, version(&inputs, text)?))?;
        }
        ["sentences", text] => {
            // Each with its name, by which a mark calls it: the unit and its place in that.
            for own in read(&inputs, &Tree::read(root)?)?.iter().filter(|own| own.text == text) {
                for Said { unit, passage, .. } in &own.units {
                    for (i, (form, part)) in passage.parts().into_iter().enumerate() {
                        writeln!(out, "{}/{}\t{form:?}\t{part}", unit.unit, i + 1)?;
                    }
                }
            }
        }
        [command @ ("list" | "marks" | "readings" | "sign" | "show"), text, ref rest @ ..] => {
            let tree = Tree::read(root)?;
            let of = (text, version(&inputs, text)?);
            let asked = [&[command], rest].concat();
            write!(
                out,
                "{}",
                marked::answer(root, &tree, of, &read(&inputs, &tree)?, &Own::default(), &asked)?
            )?;
        }
        ["left-out", text] => {
            // For a second agent, who reads what stands there all the same.
            let tree = Tree::read(root)?;
            let scope = scope::of_a_tree(root)?;
            for own in read(&inputs, &tree)?.iter().filter(|own| own.text == text) {
                for Said { unit, passage, .. } in &own.units {
                    let binds: Vec<_> =
                        passage.places_that_bind(&[]).into_iter().map(|(place, ..)| place).collect();
                    let places = passage.places_of_parts();
                    for (i, (_, place)) in places.into_iter().enumerate() {
                        let name = format!("{}/{}", unit.unit, i + 1);
                        let is_one = binds.iter().any(|own| own.start < place.end && place.start < own.end);
                        if let Some(line) = scope.of(text, &name, &[], &[]).filter(|_| is_one) {
                            writeln!(out, "{name} ({})\n  {}", line.reason, &passage.text()[place])?;
                        }
                    }
                }
            }
        }
        _ => bail!(
            "the commands are `{package} coverage`, `rules <text>`, `sentences <text>`, `list <text>`, `left-out <text>`, `marks <text> <file>`, `readings <text>`, \
             `sign <text> <lane> [<unit> …] [--but <unit> …]` and `show <text> [<unit> …]`, each with `--input <text>=<directory> …`"
        ),
    }
    Ok(())
}

/// The version of a text, which is the name of the directory that it is in.
fn version<'a>(inputs: &'a Inputs, text: &str) -> Result<&'a str> {
    let directory = inputs.iter().find(|(name, _)| name == text).map(|(_, directory)| directory);
    let directory = directory.with_context(|| format!("no `--input {text}=…`"))?;
    let name = directory.file_name().and_then(|name| name.to_str());
    name.with_context(|| format!("{} is no version", directory.display()))
}

/// What the file of rules of a text has, from all of its files. A correction is another text's, and says nothing here.
fn rules_of(text: &str, all: &[Counted]) -> Result<Rules> {
    let mut units = Vec::new();
    let mut places = BTreeSet::new();
    for own in all.iter().filter(|own| own.text == text) {
        for said in own.units.iter().filter(|said| !said.passage.is_empty()) {
            let is_one = said.passage.rules().is_empty() || places.insert((&own.cited, &said.section));
            ensure!(
                is_one,
                "{text} has rules in two units that are cited as {}: nobody could say which of them one is of",
                said.section
            );
            units.push((said.unit.unit.as_str(), &said.passage));
        }
    }
    Ok(Rules::of(units))
}

/// What is wrong with how the rules of a text are named: its file has others than the text, or a comment names one that is not there, or does
/// not say what it asks for.
fn wrong(tree: &Tree, text: &str, version: &str, all: &[Counted]) -> Result<Vec<String>> {
    let Some(files) = tree.files_of_rules(text) else { return Ok(vec![]) };
    let Some(file) = files.get(version) else {
        let write = format!("`cargo xtask coverage --rules {text}` writes it");
        return Ok(vec![format!("version {version} has no {}: {write}", rules::FILE)]);
    };
    let of_text = || all.iter().filter(|own| own.text == text);
    // Who cites a unit, or names a rule of it.
    let by = |unit: &str, rule: Option<usize>| {
        let mut own = of_text().flat_map(|own| own.units.iter().map(move |said| (&own.cited, said)));
        let (cited, said) = own.find(|(_, said)| said.unit.unit == unit)?;
        match rule {
            Some(rule) => tree.told_of_rule(cited, &said.section, rule),
            None => tree.told(cited, &said.section),
        }
    };
    let mut found = Vec::new();
    for Other { unit, rule, what } in file.against(&rules_of(text, all)?) {
        let again = by(&unit, rule).map(|told| {
            format!("hold {} to the text (`--show {text}:{unit}`), and then ", told.places().join(", "))
        });
        let rule = rule.map(|rule| format!(", rule {rule}")).unwrap_or_default();
        found.push(format!(
            "{unit}{rule} {what}: {}`cargo xtask coverage --rules {text}`",
            again.unwrap_or_default()
        ));
    }
    for own in of_text() {
        let is_there = |section: &str, rule: usize| {
            let mut units = own.units.iter().filter(|said| said.section == section);
            rule > 0 && units.any(|said| rule <= said.passage.rules().len())
        };
        for (section, rule, told) in
            tree.rules(&own.cited).filter(|(section, rule, _)| !is_there(section, *rule))
        {
            found.push(format!(
                "{} names {section}, rule {rule}, which is not there",
                told.places().join(", ")
            ));
        }
        for (at, rule) in tree.stray(&own.cited) {
            found.push(format!(
                "{at}: `{rule}` is behind no section of {}, and nobody knows of which it is: `8.1.3.5, rule 3`",
                own.cited
            ));
        }
        for at in tree.silent(&own.cited) {
            found.push(format!("{at} names rules and does not say in our own words what they ask for"));
        }
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sentences::Form;
    use crate::unit::Kind;

    /// spec 006 FR17: a text of several files says which comments cite each of its units, for they call a file by a name of its own. One that they call by its own name has nothing to say, and says that.
    #[test]
    fn files_with_names_of_their_own_say_who_cites_them() {
        let said = |unit: &str, by: &[&str]| {
            let unit = Unit {
                text: "cff".into(),
                unit: unit.into(),
                kind: Kind::Prose,
                waits: vec![],
                uses: vec![],
                excluded: None,
            };
            Said { unit, by: by.iter().map(ToString::to_string).collect(), ..Said::default() }
        };
        let of = |text: &str, cited: &str, units: Vec<Said>| Counted {
            text: text.into(),
            cited: cited.into(),
            file: format!("{cited}.pdf"),
            units,
        };
        let all = [
            of(
                "cff",
                "cff-5176",
                vec![said("5176, 12/10", &["a.lean:3", "b.lean:7"]), said("5176, 13/1", &[])],
            ),
            of("cff", "cff-5177", vec![said("5177, 2/1", &["a.lean:9"])]),
            of("x690", "x690", vec![said("8/1", &["c.lean:1"])]),
        ];
        let found = cited_by_another_name(&all);
        let shown: Vec<String> = found.iter().map(|(text, units)| cited_line(text, units)).collect();
        let expected = [
            r#"{"cited":{"5176, 12/10":["a.lean:3","b.lean:7"],"5177, 2/1":["a.lean:9"]},"text":"cff"}"#,
            r#"{"cited":{},"text":"x690"}"#,
        ];
        assert_eq!(shown, expected);
    }

    /// spec 003 FR14, spec 004 FR25: what is wrong with the rules of a text is said with the comments that name them.
    #[test]
    fn rules_are_held_to_who_names_them() {
        let said = |unit: &str, says: &str| {
            let mut passage = Passage::default();
            passage.push(says, Form::Prose);
            let unit = Unit {
                text: "x690".into(),
                unit: unit.into(),
                kind: Kind::Requirement,
                waits: vec![],
                uses: vec![],
                excluded: None,
            };
            Said { section: unit.unit.clone(), unit, passage, ..Said::default() }
        };
        let read = |units: Vec<Said>| {
            vec![Counted { text: "x690".into(), cited: "x690".into(), file: "x690.pdf".into(), units }]
        };
        let before =
            read(vec![said("4.1", "The lid shall be blue. The key must be new."), said("5", "It must be.")]);
        let mut tree = Tree::default();
        let comments =
            "/-- The lid is a blue one (X.690, 4.1, rule 1). -/ /-- X.690, 4.1, rule 2 and 5, rule 1 -/";
        tree.add("subprojects/crypto/lean/Crypto/A.lean", comments);
        let at = "subprojects/crypto/lean/Crypto/A.lean:1";
        let wrong = |tree: &Tree, all: &[Counted]| wrong(tree, "x690", "2", all).unwrap();
        // Without a file of rules the text is one that is quoted.
        assert_eq!(wrong(&tree, &before), Vec::<String>::new());
        tree.add_rules("x690", "1", rules_of("x690", &before).unwrap());
        let write = "`cargo xtask coverage --rules x690`";
        assert_eq!(wrong(&tree, &before), [format!("version 2 has no rules.txt: {write} writes it")]);
        tree.add_rules("x690", "2", rules_of("x690", &before).unwrap());
        let silent = format!("{at} names rules and does not say in our own words what they ask for");
        assert_eq!(wrong(&tree, &before), std::slice::from_ref(&silent));
        let now = read(vec![said("4.1", "The lid shall be red."), said("6", "It shall be.")]);
        let expected = [
            format!("5 is gone: {write}"),
            format!(
                "4.1, rule 1 is another sentence: hold {at} to the text (`--show x690:4.1`), and then {write}"
            ),
            format!("4.1, rule 2 is gone: hold {at} to the text (`--show x690:4.1`), and then {write}"),
            format!("6 is new: {write}"),
            format!("{at} names 4.1, rule 2, which is not there"),
            format!("{at} names 5, rule 1, which is not there"),
            silent,
        ];
        assert_eq!(wrong(&tree, &now), expected);
        tree.add(
            "subprojects/crypto/lean/Crypto/B.lean",
            "/-- The lid is blue, by rule 1 of X.690, 4.1. -/\ndef b := 1",
        );
        let of_b =
            |found: Vec<String>| found.into_iter().filter(|one| one.contains("B.lean")).collect::<Vec<_>>();
        let expected = "subprojects/crypto/lean/Crypto/B.lean:1: `rule 1` is behind no section of x690, and nobody knows of which it is: \
                        `8.1.3.5, rule 3`";
        assert_eq!(of_b(wrong(&tree, &before)), [expected]);
        // X.520 has two clauses with one number.
        let mut twice = read(vec![said("4.1", "The lid shall be red."), said("4.1 (2)", "It is.")]);
        twice[0].units[1].section = "4.1".into();
        assert!(rules_of("x690", &twice).is_ok());
        twice[0].units[1].passage.push("It shall be.", Form::Prose);
        assert!(rules_of("x690", &twice).is_err());
    }
}
