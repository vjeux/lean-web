//! The manuals of the time zone database's code that say how its lines are read: that of `zic`, its compiler (spec 017 FR3), and that of `tzset`, which says what a rule in `TZ` and in the footer of a compiled file
//! means. Each is a page as `man` shows it, with its headings in the first column. Its sentences are units like those of any text (spec 004 FR25).

use std::path::PathBuf;

use anyhow::{Context as _, Result, ensure};
use units::sentences::{Form, Passage};
use units::{Counted, Said, Tree, Unit};

/// The name of the input, and the files of it that are read, each with what stands in front of the names of its sections.
pub const INPUT: &str = "zic";
const FILES: [(&str, &str); 2] = [("tzcode/zic.8.txt", ""), ("tzcode/newtzset.3.txt", "tzset-")];

/// The units of the manuals, if they are one of the inputs.
pub fn coverage(inputs: &[(String, PathBuf)], _: &Tree) -> Result<Vec<Counted>> {
    let mut found = Vec::new();
    for (name, directory) in inputs {
        ensure!(name == INPUT, "{name} is no text that this program reads");
        for (file, start) in FILES {
            let path = directory.join(file);
            let page =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            let units = sections(&page).into_iter().map(|(name, passage)| Said {
                unit: Unit { text: INPUT.to_string(), unit: format!("{start}{name}"), ..Unit::default() },
                section: format!("{start}{name}"),
                passage,
                ..Said::default()
            });
            found.push(Counted {
                text: INPUT.to_string(),
                cited: INPUT.to_string(),
                file: file.to_string(),
                units: units.collect(),
            });
        }
    }
    Ok(found)
}

/// The sections of a page by their headings, in one word each; the second of a name has a number. The first line and the last one are about the page itself.
fn sections(page: &str) -> Vec<(String, Passage)> {
    let lines: Vec<&str> = page.lines().collect();
    let own = &lines[lines.len().min(1)..lines.len().saturating_sub(1)];
    let mut found: Vec<(String, Passage)> = Vec::new();
    let mut block: Vec<&str> = Vec::new();
    for line in own.iter().chain([&""]) {
        if !line.trim().is_empty() && line.starts_with(' ') {
            block.push(line);
            continue;
        }
        if let Some((_, passage)) = found.last_mut().filter(|_| !block.is_empty()) {
            let (text, form) = paragraph(&block);
            passage.push(&text, form);
        }
        block.clear();
        if !line.trim().is_empty() {
            let name = line.trim().replace(' ', "-");
            let before = found.iter().filter(|(own, _)| own.split('.').next() == Some(&name)).count();
            let name = if before == 0 { name } else { format!("{name}.{}", before + 1) };
            found.push((name, Passage::default()));
        }
    }
    found.retain(|(_, passage)| !passage.is_empty());
    found
}

/// What a block of lines says. Columns are apart by two spaces and more, in lines that are further to the right than the first of a paragraph can be. The name of an entry stands to
/// the left of what is said about it, which begins in the 15th column, or above that.
fn paragraph(block: &[&str]) -> (String, Form) {
    let indentation = |line: &str| line.len() - line.trim_start().len();
    let has_columns = |line: &str| line.trim().contains("  ") && !line.trim().contains(".  ");
    if block.iter().all(|line| indentation(line) % 7 != 0) && block.iter().any(|line| has_columns(line)) {
        return (block.join("\n"), Form::Notation);
    }
    let mut lines: Vec<String> =
        block.iter().map(|line| line.split_whitespace().collect::<Vec<_>>().join(" ")).collect();
    if indentation(block[0]) == 7 && block.get(1).is_some_and(|line| indentation(line) == 14) {
        let beside = block[0].char_indices().nth(13).filter(|(_, sign)| *sign == ' ');
        let (name, rest) = beside.map_or((block[0], ""), |(place, _)| block[0].split_at(place));
        lines[0] = format!("{}: {}", name.trim(), rest.trim());
    }
    (lines.join(" "), Form::Prose)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: a page of a manual has sections by its headings, entries with their names, and lines in columns, which are a notation.
    #[test]
    fn a_manual_is_taken_apart() {
        let page = "hat(8)            Hats           hat(8)\n\nNAME\n       hat - a hat\n\nFILES\n       A hat must be worn.  It can be\n       old.\n\n         Hat  NAME  AGE\n\n       NAME   Gives the name.  It has\n              letters.\n\n       AGE/YEARS\n              Gives the age.\n\n       STDOFF The offset, in\n              hours.\n\nFILES\n       /hat   A hat.\n\nHats              2026           hat(8)";
        let found = sections(page);
        let names: Vec<&str> = found.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, ["NAME", "FILES", "FILES.2"]);
        let parts = found[1].1.parts();
        let parts: Vec<(bool, &str)> =
            parts.iter().map(|(form, text)| (*form == Form::Prose, *text)).collect();
        assert_eq!(
            parts,
            [
                (true, "A hat must be worn."),
                (true, "It can be old."),
                (false, "Hat NAME AGE"),
                (true, "NAME: Gives the name."),
                (true, "It has letters."),
                (true, "AGE/YEARS: Gives the age."),
                (true, "STDOFF: The offset, in hours."),
            ]
        );
    }
}
