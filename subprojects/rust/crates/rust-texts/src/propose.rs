//! Which definition of the Lean says which sentence, by its words: `rust-texts propose [<directory> …]` reads the modules in `lean/Rust/<directory>/` and prints a mark for each part of a text that has none yet,
//! where a definition quotes six words of it in a row, all of a shorter one, or names it by its number, `rule/2`. Behind them come the parts of the same rules that nothing says. What is proposed is for whoever
//! wrote the Lean to hold to the sentence; `cargo xtask coverage --mark` takes what is left of it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use anyhow::{Context as _, Result};
use units::marks::Declared;

use crate::text::Text;

/// How many words in a row say that a sentence is meant.
const IN_A_ROW: usize = 6;

/// The words of a text in small letters, each between spaces, without what only shows how they are written.
fn words(text: &str) -> Vec<String> {
    let plain = text.to_lowercase().replace(['`', '*', '_'], "");
    let is_one = |c: char| c.is_ascii_alphanumeric() || "<>=&|!+%^-".contains(c);
    plain.split(|c: char| !is_one(c)).filter(|word| !word.is_empty()).map(str::to_string).collect()
}

/// The parts of a text, each with its unit, its number and its words.
pub struct Parts {
    /// By the name of a unit its parts: whether each is code, and what it says.
    units: BTreeMap<String, Vec<(bool, String)>>,
    /// The whole names of what comments call by the end, `fls_8a8qhzjw5hax`.
    short: BTreeMap<String, String>,
}

impl Parts {
    pub fn of(texts: &[&Text]) -> Parts {
        let (mut units, mut short) = (BTreeMap::new(), BTreeMap::new());
        for text in texts {
            for counted in text.counted() {
                for said in counted.units {
                    let name = said.unit.unit.clone();
                    if let Some((_, end)) = name.rsplit_once('.').filter(|(_, end)| end.starts_with("fls_")) {
                        short.insert(end.to_string(), name.clone());
                    }
                    let parts = said.passage.parts().into_iter();
                    let of_part = |(form, words): (units::sentences::Form, &str)| {
                        (form == units::sentences::Form::Code, words.to_string())
                    };
                    units.insert(name, parts.map(of_part).collect());
                }
            }
        }
        Parts { units, short }
    }

    /// What a comment names: each unit, with the number of the part behind it where there is one.
    fn named(&self, comment: &str) -> BTreeMap<&str, BTreeSet<usize>> {
        let mut found: BTreeMap<&str, BTreeSet<usize>> = BTreeMap::new();
        let is_name = |c: char| c.is_ascii_alphanumeric() || "._-/".contains(c);
        for word in comment.split(|c: char| !is_name(c)) {
            let (name, number) = word.split_once('/').unwrap_or((word, ""));
            let name = name.trim_matches('.');
            let whole = self.short.get(name).map_or(name, String::as_str);
            if let Some((own, _)) = self.units.get_key_value(whole) {
                found.entry(own).or_default().extend(number.trim_end_matches('.').parse::<usize>().ok());
            }
        }
        found
    }
}

/// Whether the words of a sentence stand in those of a comment, as many in a row as say that it is meant.
fn is_quoted(sentence: &[String], comment: &str) -> bool {
    let most = IN_A_ROW.min(sentence.len());
    most > 0 && sentence.windows(most).any(|own| comment.contains(&format!(" {} ", own.join(" "))))
}

/// The marks that the Lean proposes, and the parts of the same rules that it doesn't say.
pub fn propose(parts: &Parts, modules: &[String], marked: &BTreeSet<String>) -> (String, String) {
    let mut by: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut touched = BTreeSet::new();
    for module in modules {
        for own in Declared::of(module) {
            let text: Vec<&str> = module.lines().skip(own.lines.start).take(own.lines.len()).collect();
            let text = text.join("\n");
            let said = format!(" {} ", words(&text).join(" "));
            for (unit, numbers) in parts.named(&text) {
                touched.insert(unit);
                let all = &parts.units[unit];
                for (i, (_, sentence)) in all.iter().enumerate() {
                    if numbers.contains(&(i + 1)) || is_quoted(&words(sentence), &said) {
                        let names = by.entry(format!("{unit}/{}", i + 1)).or_default();
                        if !names.contains(&own.name) {
                            names.push(own.name.clone());
                        }
                    }
                }
            }
        }
    }
    let (mut proposed, mut others) = (String::new(), String::new());
    let is_marked = |unit: &str, name: &str| marked.contains(unit) || marked.contains(name);
    for unit in touched {
        for (i, (is_code, sentence)) in parts.units[unit].iter().enumerate() {
            let name = format!("{unit}/{}", i + 1);
            let short: String = sentence.chars().take(170).collect();
            match by.get(&name) {
                _ if is_marked(unit, &name) => {}
                Some(names) => {
                    let _ = writeln!(proposed, "{name} {}\n  {short}", names.join(", "));
                }
                None => {
                    let _ = writeln!(others, "{name}{} {short}", if *is_code { " (code)" } else { "" });
                }
            }
        }
    }
    (proposed, others)
}

/// The names that have a mark already, in the files of both texts.
pub fn marked(files: &[&Path]) -> Result<BTreeSet<String>> {
    let mut found = BTreeSet::new();
    for file in files {
        let all = fs::read_to_string(file).with_context(|| format!("reading {}", file.display()))?;
        let names = all
            .lines()
            .filter(|line| !line.starts_with([' ', '#']))
            .filter_map(|line| line.split(' ').next());
        found.extend(names.map(str::to_string));
    }
    Ok(found)
}

/// The modules in these directories of the library.
pub fn modules(lean: &Path, directories: &[&str]) -> Result<Vec<String>> {
    let mut found = Vec::new();
    for directory in directories {
        let directory = lean.join(directory);
        let all = fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?;
        let mut files = all.map(|entry| Ok(entry?.path())).collect::<Result<Vec<_>>>()?;
        files.sort();
        for file in files.iter().filter(|file| file.extension().is_some_and(|end| end == "lean")) {
            found.push(fs::read_to_string(file)?);
        }
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_definition_says_what_it_quotes_or_numbers() {
        let all = |sentences: &[&str]| sentences.iter().map(|one| (false, one.to_string())).collect();
        let parts = Parts {
            units: BTreeMap::from([
                (
                    "a.b".to_string(),
                    all(&[
                        "One two three four five six seven.",
                        "It may be wrong.",
                        "No one says this here.",
                    ]),
                ),
                ("c.fls_x".to_string(), all(&["Short one."])),
            ]),
            short: BTreeMap::from([("fls_x".to_string(), "c.fls_x".to_string())]),
        };
        let lean = "namespace N\n\n/-- \"two three four five six seven\" (a.b), and a.b/2. \"Short one\" (fls_x) -/\ndef f : Nat := 1\n\nend N\n".to_string();
        let (proposed, others) = propose(&parts, &[lean], &BTreeSet::new());
        assert_eq!(
            proposed,
            "a.b/1 N.f\n  One two three four five six seven.\na.b/2 N.f\n  It may be wrong.\nc.fls_x/1 N.f\n  Short one.\n"
        );
        assert_eq!(others, "a.b/3 No one says this here.\n");
    }
}
