//! Which sentences of a text our Lean cites, by its comments and by the places where it stops or asks (spec 072 FR3, FR9): `C23 6.5.7p9/1` is a sentence, `C23 6.5.7p9` all of a paragraph,
//! and `refuse "6.5.7" 2` the paragraph whose rule is broken there. What cites a sentence is the declaration in whose lines that stands.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result};
use units::Counted;
use units::marks::Declared;

/// A place as Lean names it: a clause, a paragraph of it and a sentence of that, as far as it says so.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Cited {
    pub clause: String,
    pub paragraph: Option<String>,
    pub sentence: Option<usize>,
}

/// The place that some text begins with, and how long that is.
fn place(text: &str) -> Option<(Cited, usize)> {
    let is_of_clause = |c: char| c.is_ascii_digit() || c == '.' || c.is_ascii_uppercase();
    let clause = text.find(|c| !is_of_clause(c)).unwrap_or(text.len());
    let own = text[..clause].trim_end_matches('.');
    let has_number = own.chars().any(|c| c.is_ascii_digit());
    if own.is_empty() || !has_number || own.chars().filter(char::is_ascii_uppercase).count() > 1 {
        return None;
    }
    let cited = Cited { clause: own.into(), paragraph: None, sentence: None };
    let Some(rest) = text[own.len()..].strip_prefix('p') else { return Some((cited, own.len())) };
    let digits = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
    if digits == 0 {
        return Some((cited, own.len()));
    }
    let has_letter = rest[digits..].starts_with(|c: char| c.is_ascii_lowercase())
        && !rest[digits + 1..].starts_with(|c: char| c.is_ascii_alphanumeric());
    let end = digits + usize::from(has_letter);
    let mut cited = Cited { paragraph: Some(rest[..end].into()), ..cited };
    let mut length = own.len() + 1 + end;
    if let Some(rest) = rest[end..].strip_prefix('/') {
        let digits = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
        if let Ok(sentence) = rest[..digits].parse() {
            cited.sentence = Some(sentence);
            length += 1 + digits;
        }
    }
    Some((cited, length))
}

/// What the comments and the code of some lines cite: single places, and ranges of them.
pub fn cited(text: &str, prefix: &str) -> Vec<(Cited, Option<Cited>)> {
    let mut found: Vec<(Cited, Option<Cited>)> = Vec::new();
    for (at, _) in text.match_indices(prefix) {
        let mut rest = &text[at + prefix.len()..];
        while let Some((own, length)) = place(rest) {
            rest = &rest[length..];
            let mut last = None;
            // Comments are broken into lines anywhere.
            let after = rest.trim_start();
            if let Some(next) = after.strip_prefix("to ")
                && let Some((own, length)) = place(next.trim_start())
            {
                last = Some(own);
                rest = &next.trim_start()[length..];
            }
            found.push((own, last));
            let after = rest.trim_start();
            let next =
                [",", "and ", "or "].iter().find_map(|word| after.strip_prefix(word)).map(str::trim_start);
            match next {
                Some(next) => rest = next.strip_prefix(prefix).unwrap_or(next),
                None => break,
            }
        }
    }
    // `refuse "6.5.7" 2`, and a place that is handed on to what refuses.
    for (at, _) in text.match_indices('"') {
        let rest = &text[at + 1..];
        let Some((own, length)) = place(rest) else { continue };
        let Some(number) = rest[length..].strip_prefix("\" ").or_else(|| rest[length..].strip_prefix("\", "))
        else {
            continue;
        };
        let digits = number.find(|c: char| !c.is_ascii_digit()).unwrap_or(number.len());
        let is_open = text[..at].trim_end().ends_with("unsupported");
        if own.paragraph.is_none() && digits > 0 && !is_open && own.clause.contains('.') {
            found.push((Cited { paragraph: Some(number[..digits].into()), ..own }, None));
        }
    }
    found
}

/// Every Lean file below a directory but the generated ones; none below one that is not there.
fn files(directory: &Path) -> Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    if !directory.is_dir() {
        return Ok(found);
    }
    for entry in std::fs::read_dir(directory).with_context(|| format!("{}", directory.display()))? {
        let path = entry?.path();
        if path.is_dir() {
            if path.file_name().is_none_or(|name| name != "Gen") {
                found.extend(files(&path)?);
            }
        } else if path.extension().is_some_and(|extension| extension == "lean") {
            found.push(path);
        }
    }
    found.sort();
    Ok(found)
}

/// The sentences that our Lean cites, by their names, each with the declarations that do; and what of the places is not in the text.
pub type Found = (BTreeMap<String, BTreeSet<String>>, Vec<String>);

/// The sentences of a text with the declarations in some directories that cite each, by the name of the sentence. Places that the text has not got stand beside them.
pub fn read(counted: &Counted, directories: &[&Path], prefix: &str) -> Result<Found> {
    // The sentences in their order, by clause and paragraph.
    let mut order: Vec<(String, String, String)> = Vec::new();
    for said in &counted.units {
        let name = &said.unit.unit;
        let (clause, paragraph) = name.rsplit_once(".p").unwrap_or((name, ""));
        for (sentence, _) in said.passage.places_of_parts().iter().enumerate() {
            order.push((clause.into(), paragraph.into(), format!("{name}/{}", sentence + 1)));
        }
    }
    let mut found: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut unknown = Vec::new();
    let all: Vec<Vec<PathBuf>> =
        directories.iter().map(|directory| files(directory)).collect::<Result<_>>()?;
    for file in all.into_iter().flatten() {
        let text = std::fs::read_to_string(&file)?;
        let lines: Vec<&str> = text.lines().collect();
        let declared = Declared::of(&text);
        for own in &declared {
            // What stands in a field or a constructor is that one's.
            let is_inner = |line: usize| {
                declared.iter().any(|other| {
                    other.lines.contains(&line)
                        && other.lines.len() < own.lines.len()
                        && other.name != own.name
                })
            };
            let said: String = own
                .lines
                .clone()
                .filter(|line| !is_inner(*line))
                .filter_map(|line| lines.get(line))
                .fold(String::new(), |all, line| all + line + "\n");
            for (first, last) in cited(&said, prefix) {
                let is_of = |own: &Cited, (clause, paragraph, name): &(String, String, String)| {
                    // A clause alone that has only others in it is all of those.
                    let is_whole =
                        own.paragraph.is_none() && !order.iter().any(|(other, _, _)| *other == own.clause);
                    (*clause == own.clause
                        || (is_whole
                            && clause
                                .strip_prefix(own.clause.as_str())
                                .is_some_and(|rest| rest.starts_with('.'))))
                        && own.paragraph.as_ref().is_none_or(|number| number == paragraph)
                        && own.sentence.is_none_or(|number| name.ends_with(&format!("/{number}")))
                };
                let start = order.iter().position(|unit| is_of(&first, unit));
                let end = order.iter().rposition(|unit| is_of(last.as_ref().unwrap_or(&first), unit));
                match (start, end) {
                    (Some(start), Some(end)) if start <= end => {
                        for (_, _, name) in &order[start..=end] {
                            found.entry(name.clone()).or_default().insert(own.name.clone());
                        }
                    }
                    _ => unknown.push(format!("{}: {} cites {first:?} {last:?}", file.display(), own.name)),
                }
            }
        }
    }
    Ok((found, unknown))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(clause: &str, paragraph: Option<&str>, sentence: Option<usize>) -> Cited {
        Cited { clause: clause.into(), paragraph: paragraph.map(Into::into), sentence }
    }

    /// spec 072 FR3: a comment and the code name places in these forms.
    #[test]
    fn places_are_cited() {
        let text = "/-- One (C23 6.5.7p9/1, 6.5.8p2 and G.2p3) or (C23 6.2.7p1/3 to 6.2.7p1/9). -/\n  if x then refuse \"6.7.6\" 2 else unsupported \"6.7.6\" 3";
        assert_eq!(
            cited(text, "C23 "),
            [
                (of("6.5.7", Some("9"), Some(1)), None),
                (of("6.5.8", Some("2"), None), None),
                (of("G.2", Some("3"), None), None),
                (of("6.2.7", Some("1"), Some(3)), Some(of("6.2.7", Some("1"), Some(9)))),
                (of("6.7.6", Some("2"), None), None),
            ]
        );
    }
}
