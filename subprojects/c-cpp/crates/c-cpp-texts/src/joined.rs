//! Whether our Lean has what the lists of C23 ask for (spec 072 FR5, FR9): each entry of Annex J its question, what stops there or its field, and each paragraph of constraints its check.
//!
//! The lists are those of `Gen/Lists.lean`, so that nobody needs ISO's text for this. An entry of J.1 is joined by a question with its place (`ask "6.4.6" 7 2`), one of J.2 by what stops there,
//! in the code (`undefined "6.5.7" 9`) or at the end of a program of the suite, one of J.3 and J.4 by a declaration that cites it, and a constraint by a program that breaks it. What holds in
//! another way has a line in `spec-data/iso9899/2024/joined.txt`, which names a declaration or a program for it.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use units::marks::Declared;

use crate::cites;

/// A paragraph, by its clause and its number.
type At = (String, u32);

/// The entries of each list by the name that the annex gives it, `J.2`, and the paragraphs of constraints as entries of `constraints`, each by its own name.
fn lists(text: &str) -> Result<Vec<(String, Vec<At>)>> {
    let mut found = Vec::new();
    for (name, list) in [
        ("unspecified", "J.1"),
        ("undefined", "J.2"),
        ("implementationDefined", ""),
        ("localeSpecific", "J.4"),
    ] {
        let own = definition(text, name)?;
        // A list of lists has the name of each in front of it.
        let mut list = list.to_string();
        for part in own.split("⟩]⟩") {
            if let Some((_, rest)) = part.split_once("(\"J.") {
                let (name, _) = rest.split_once('"').context("a list has a name")?;
                list = format!("J.{name}");
            }
            let Some((before, places)) = part.rsplit_once(", [⟨\"") else { continue };
            let digits = before
                .rfind(|c: char| !c.is_ascii_digit())
                .map_or(0, |at| at + before[at..].chars().next().map_or(1, char::len_utf8));
            let number: u32 = before[digits..].parse().with_context(|| format!("no number in `{before}`"))?;
            found.push((format!("{list}/{number}"), places_in(&format!("⟨\"{places}⟩"))));
        }
    }
    for (clause, number) in places_in(definition(text, "constraints")?) {
        found.push((format!("{clause}p{number}"), vec![(clause, number)]));
    }
    Ok(found)
}

/// What stands in a definition of the generated file.
fn definition<'a>(text: &'a str, name: &str) -> Result<&'a str> {
    let Some((_, rest)) = text.split_once(&format!("\ndef {name} ")) else { bail!("no list `{name}`") };
    Ok(rest.split("\n\n").next().unwrap_or(rest))
}

/// Every place in some Lean, `⟨"6.5.7", 9⟩`, or `"6.5.7" 9` as what asks and stops has it.
fn places_in(text: &str) -> Vec<At> {
    let mut found = Vec::new();
    for (at, _) in text.match_indices('"') {
        let Some((clause, rest)) = text[at + 1..].split_once('"') else { continue };
        let is_clause = clause.len() < 16
            && clause.starts_with(|c: char| c.is_ascii_digit() || c.is_ascii_uppercase())
            && clause.chars().all(|c| c.is_ascii_alphanumeric() || c == '.');
        let rest = rest.trim_start_matches([' ', ',']);
        let digits = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
        if is_clause && let Ok(number) = rest[..digits].parse() {
            found.push((clause.to_string(), number));
        }
    }
    found
}

/// The places behind a word of the code: `ask "6.4.6" 7`, the same with a clause that depends on something, `undefined (if isWide then "7.31.2.2" else "7.23.6.2") 15`, and with one that has a
/// name, `undefined here 12`, which the file says in some line, `let here := if isWide then "7.31.2.2" else "7.23.6.2"`.
fn places_behind(text: &str, word: &str) -> Vec<At> {
    let clauses = |text: &str| -> Vec<String> {
        text.split('"').skip(1).step_by(2).map(str::to_string).filter(|own| own.contains('.')).collect()
    };
    let mut found = Vec::new();
    for (at, _) in text.match_indices(word) {
        let line = text[at + word.len()..].split('\n').next().unwrap_or_default();
        let (names, rest) = if let Some(rest) = line.strip_prefix('(') {
            let Some((inside, rest)) = rest.split_once(") ") else { continue };
            (clauses(inside), rest)
        } else if let Some(rest) = line.strip_prefix("here ") {
            let lines = text.match_indices("let here := ").map(|(at, _)| text[at..].split('\n').next());
            (lines.flatten().flat_map(clauses).collect(), rest)
        } else {
            found.extend(places_in(line).into_iter().next());
            continue;
        };
        let digits = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
        if let Ok(number) = rest[..digits].parse() {
            found.extend(names.into_iter().map(|name| (name, number)));
        }
    }
    found
}

/// What the code and the programs have.
#[derive(Default)]
struct Has {
    /// The declarations of the code and the names of the programs.
    names: BTreeSet<String>,
    asked: BTreeSet<At>,
    stops: BTreeSet<At>,
    cited: BTreeSet<At>,
    /// Where a program of the suite ends.
    ends: BTreeSet<At>,
}

impl Has {
    fn read(lean: &Path, programs: &Path) -> Result<Has> {
        let mut has = Has::default();
        for file in cites::files(lean)? {
            let text = std::fs::read_to_string(&file)?;
            has.names.extend(Declared::of(&text).into_iter().map(|own| own.name));
            let places = |word: &str| places_behind(&text, word);
            has.asked.extend(["ask ", ".choose ", "⟨"].into_iter().flat_map(places));
            let words = ["undefined ", "critical ", "note ", "refuse ", "⟨"];
            has.stops.extend(words.into_iter().flat_map(places));
            for (first, last) in cites::cited(&text, "C23 ") {
                for place in std::iter::once(&first).chain(&last) {
                    if let Some(Ok(number)) = place.paragraph.as_ref().map(|own| own.parse()) {
                        has.cited.insert((place.clause.clone(), number));
                    }
                }
            }
        }
        for entry in std::fs::read_dir(programs)? {
            let path = entry?.path();
            if path.extension().is_none_or(|extension| extension != "txt") {
                continue;
            }
            for line in std::fs::read_to_string(&path)?.lines().filter(|line| !line.starts_with('#')) {
                let [name, _, ends, _] = line.splitn(4, " | ").collect::<Vec<_>>()[..] else { continue };
                has.names.insert(name.to_string());
                for end in ends.split(" or ") {
                    let Some(place) =
                        ["undefined: ", "refused: "].iter().find_map(|word| end.strip_prefix(word))
                    else {
                        continue;
                    };
                    let place = place.split(',').next().unwrap_or(place);
                    if let Some((clause, number)) = place.split_once('p')
                        && let Ok(number) = number.parse()
                    {
                        has.ends.insert((clause.to_string(), number));
                    }
                }
            }
        }
        Ok(has)
    }
}

/// What nothing joins, each by its name with its places; and lines of `joined.txt` for what is joined without one.
fn open(lists: &[(String, Vec<At>)], has: &Has, notes: &str) -> Result<Vec<String>> {
    let lines = notes.lines().filter(|line| !line.is_empty() && !line.starts_with('#'));
    let mut notes: BTreeMap<&str, &str> = lines
        .map(|line| line.split_once(' ').with_context(|| format!("`{line}` says nothing")))
        .collect::<Result<_>>()?;
    let mut wrong = Vec::new();
    for (name, places) in lists {
        let any = |all: &[&BTreeSet<At>]| places.iter().any(|own| all.iter().any(|set| set.contains(own)));
        let is_joined = match name.split('/').next().unwrap_or(name) {
            "J.1" => any(&[&has.asked]),
            "J.2" => any(&[&has.stops, &has.ends]),
            list if list.starts_with("J.") => any(&[&has.cited, &has.asked, &has.stops]),
            _ => any(&[&has.ends]),
        };
        let shown: Vec<String> = places.iter().map(|(clause, number)| format!("{clause}p{number}")).collect();
        match (is_joined, notes.remove(name.as_str()).is_some()) {
            (false, false) => wrong.push(format!("{name}: nothing has {}", shown.join(", "))),
            (true, true) => {
                wrong.push(format!("{name}: {} is there, and joined.txt has a line", shown.join(", ")))
            }
            _ => {}
        }
    }
    ensure!(notes.is_empty(), "joined.txt has lines for what is in no list: {:?}", notes.keys());
    Ok(wrong)
}

/// The lines of `joined.txt` that name nothing, or something that is neither a declaration nor a program.
fn nameless(has: &Has, notes: &str) -> Vec<String> {
    let is_there = |name: &str| {
        has.names.contains(name) || has.names.iter().any(|own| own.ends_with(&format!(".{name}")))
    };
    let lines = notes.lines().filter(|line| !line.is_empty() && !line.starts_with('#'));
    let is_wrong = |line: &&str| {
        let mut names = line.split('`').skip(1).step_by(2).peekable();
        names.peek().is_none() || !names.all(|name| is_there(name) || name == "va_list")
    };
    lines.filter(is_wrong).map(str::to_string).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all() -> Vec<String> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let lists = lists(&std::fs::read_to_string(root.join("lean/IsoC/Gen/Lists.lean")).unwrap()).unwrap();
        let of = |list: &str| lists.iter().filter(|(name, _)| name.starts_with(list)).count();
        assert_eq!([of("J.1/"), of("J.2/"), of("J.3."), of("J.4/")], [63, 221, 139, 15]);
        assert!(lists.len() > 590, "{} places", lists.len());
        let has = Has::read(&root.join("lean/IsoC"), &root.join("tests/programs")).unwrap();
        let notes = std::fs::read_to_string(root.join("spec-data/iso9899/2024/joined.txt")).unwrap();
        assert_eq!(nameless(&has, &notes), Vec::<String>::new());
        open(&lists, &has, &notes).unwrap()
    }

    /// spec 072 FR5: each entry of Annex J has its question, what stops there or its field, or a line that says how it holds.
    #[test]
    fn every_entry_is_joined() {
        let open: Vec<String> = all().into_iter().filter(|line| line.starts_with("J.")).collect();
        assert!(open.is_empty(), "{}", open.join("\n"));
    }

    /// spec 072 FR9: each paragraph of constraints has a program that breaks it, or a line that says by which other one it is broken.
    #[test]
    fn every_constraint_has_its_check() {
        let open: Vec<String> = all().into_iter().filter(|line| !line.starts_with("J.")).collect();
        assert!(open.is_empty(), "{}", open.join("\n"));
    }

    #[test]
    fn places_of_a_definition_are_read() {
        let of = |text: &str| places_in(text);
        assert_eq!(of("\"6.4.6\" 7 2) = 1"), [("6.4.6".to_string(), 7)]);
        assert_eq!(of("⟨\"7.31.4.6.8\", 3⟩, \"no place\" 3"), [("7.31.4.6.8".to_string(), 3)]);
        let code = "let here := if isWide then \"7.31.2.3\" else \"7.23.6.3\"\nif x then undefined here 12\nundefined (if y then \"6.1\" else \"6.2\") 15 -- \"6.3\" 4\n";
        let found = places_behind(code, "undefined ");
        let names: Vec<String> = found.iter().map(|(clause, number)| format!("{clause}p{number}")).collect();
        assert_eq!(names, ["7.31.2.3p12", "7.23.6.3p12", "6.1p15", "6.2p15"]);
        let lists =
            lists("\ndef unspecified : X := [\n  ⟨1, [⟨\"5.2.2.1\", 1⟩]⟩, ⟨2, [⟨\"5.3.3\", 1⟩, ⟨\"6.1\", 2⟩]⟩]\n\ndef undefined : X := []\n\ndef implementationDefined : X := [\n  (\"J.3.2\", [\n    ⟨1, [⟨\"5.1\", 3⟩]⟩])]\n\ndef localeSpecific : X := []\n\ndef constraints : X := [\n  ⟨\"6.5.6\", 2⟩]\n\n")
                .unwrap();
        let names: Vec<&str> = lists.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, ["J.1/1", "J.1/2", "J.3.2/1", "6.5.6p2"]);
        assert_eq!(lists[1].1.len(), 2);
    }
}
