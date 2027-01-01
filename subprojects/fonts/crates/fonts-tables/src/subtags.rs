//! The subtags that a tag for a language can have: IANA's registry, which BCP 47 (RFC 5646 §3) keeps there. `spec-data/language-subtags/<date of the registry>/subtags.txt` has these rows.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

/// The file of the registry.
pub const REGISTRY: &str = "language-subtag-registry";

const HEAD: &str = "\
# The subtags of IANA's Language Subtag Registry, by its records (RFC 5646 §3.1). `fonts-tables take` writes this file.
#   language | <subtag> | <the script that it need not say, or nothing>
#   extlang  | <subtag> | <the language that it belongs to>
#   script, region and variant | <subtag> |
# A subtag with two dots names all from the one to the other.
";

/// The kinds of subtags, in the order of a tag.
const KINDS: [&str; 5] = ["language", "extlang", "script", "region", "variant"];

/// The rows of the registry.
pub fn take(registry: &str) -> Result<String> {
    let mut out = HEAD.to_string();
    let mut count = [0; KINDS.len()];
    for record in registry.split("%%\n").skip(1) {
        // A line that begins with a space goes on with the one before it, which only comments and descriptions do.
        let field = |name: &str| {
            record.lines().find_map(|line| line.strip_prefix(name)?.strip_prefix(": ").map(str::trim))
        };
        let kind = field("Type").with_context(|| format!("a record without a type: {record}"))?;
        let Some(at) = KINDS.iter().position(|name| *name == kind) else {
            ensure!(
                ["grandfathered", "redundant"].contains(&kind) && field("Tag").is_some(),
                "a record of another type: {record}"
            );
            continue;
        };
        let subtag = field("Subtag").with_context(|| format!("a record without a subtag: {record}"))?;
        let more = match kind {
            "language" => field("Suppress-Script").unwrap_or_default(),
            "extlang" => field("Prefix").with_context(|| format!("no prefix: {record}"))?,
            _ => "",
        };
        count[at] += 1;
        let _ = writeln!(out, "{}", format!("{kind} | {subtag} | {more}").trim_end());
    }
    ensure!(count.iter().all(|found| *found > 100), "too few subtags: {count:?}");
    Ok(out)
}

/// The module `Fonts.Gen.Subtags`. The subtags of a kind are one string with spaces, as the registry writes them, so that ten thousand of them are quick to read.
pub fn module(rows: &str) -> Result<String> {
    let mut lists: [Vec<String>; KINDS.len()] = Default::default();
    let (mut scripts, mut prefixes) = (vec![], vec![]);
    for line in rows.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
        let cells: Vec<&str> = line.split('|').map(str::trim).collect();
        let [kind, subtag, more] = cells[..] else { bail!("`{line}` is no row") };
        let at = KINDS.iter().position(|name| *name == kind);
        let at = at.with_context(|| format!("`{line}` has no kind"))?;
        match (kind, more) {
            ("language", script) if !script.is_empty() => {
                scripts.push(format!("(\"{subtag}\", \"{script}\")"));
            }
            ("extlang", language) => prefixes.push(format!("(\"{subtag}\", \"{language}\")")),
            _ => {}
        }
        lists[at].push(subtag.to_string());
    }
    let mut out = "\
/-! # The subtags of languages, scripts, regions and variants

Written by `fonts-tables gen` from IANA's Language Subtag Registry, and not by hand. In each list a subtag with two dots names all from the one to the other, which are for private use. -/

namespace Fonts.Subtags
"
    .to_string();
    let words = ["languages", "extendedLanguages", "scripts", "regions", "variants"];
    let says = [
        "The languages that are registered.",
        "The extended languages, which stand behind a language.",
        "The scripts.",
        "The regions.",
        "The variants.",
    ];
    for ((name, says), list) in words.iter().zip(says).zip(&lists) {
        ensure!(!list.is_empty(), "there is no row for {name}");
        let _ = write!(out, "\n/-- {says} -/\ndef {name} : String :=\n{}\n", text(list));
    }
    for (name, says, list) in [
        (
            "usualScripts",
            "The script that a language is usually written in, where a tag need not say it.",
            &scripts,
        ),
        ("languagesOfExtended", "The language that an extended one stands behind.", &prefixes),
    ] {
        ensure!(!list.is_empty(), "there is no row for {name}");
        let _ = write!(
            out,
            "\n/-- {says} -/\ndef {name} : List (String × String) :=\n  {}\n",
            crate::lists::filled(list)
        );
    }
    out.push_str("\nend Fonts.Subtags\n");
    Ok(out)
}

/// A string literal of words, in lines of no more than 150 signs.
fn text(words: &[String]) -> String {
    let mut lines = vec![String::new()];
    for word in words {
        if lines.last().is_some_and(|line| line.len() + word.len() > 146) {
            lines.push(String::new());
        }
        let line = lines.last_mut().expect("there is a line");
        if !line.is_empty() {
            line.push(' ');
        }
        line.push_str(word);
    }
    // `\` at the end of a line leaves out the line break and the spaces behind it, so that a space stands before it.
    format!("  \"{}\"", lines.join(" \\\n   "))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR1: the rows have each subtag of the registry with what a tag needs to know of it, and the module has all of them.
    #[test]
    fn subtags_have_their_records() {
        let record = |kind: &str, subtag: &str, more: &str| {
            format!("%%\nType: {kind}\nSubtag: {subtag}\nDescription: a\n  b\nAdded: 2005-10-16\n{more}")
        };
        let mut registry = "File-Date: 2026-12-29\n".to_string();
        for kind in KINDS {
            let prefix = if kind == "extlang" { "Prefix: zh\n" } else { "" };
            for k in 0..120 {
                registry += &record(kind, &format!("{}x{k}", &kind[..1]), prefix);
            }
        }
        registry += &record("language", "ja", "Suppress-Script: Jpan\n");
        registry += &record("script", "Qaaa..Qabx", "");
        registry += "%%\nType: redundant\nTag: az-Arab\nDescription: c\nAdded: 2003-05-30\n";
        let taken = take(&registry).unwrap();
        let rows =
            ["language | ja | Jpan", "extlang | ex7 | zh", "script | Qaaa..Qabx |", "variant | vx119 |"];
        for line in rows {
            assert!(taken.lines().any(|row| row == line), "{line}");
        }
        assert!(!taken.contains("az-Arab"));
        let module = module(&taken).unwrap();
        for part in [
            "def languages : String :=\n  \"lx0 lx1 ",
            "(\"ja\", \"Jpan\")",
            "sx119 Qaaa..Qabx\"\n",
            "(\"ex7\", \"zh\")",
            "lx119 ja\"\n",
        ] {
            assert!(module.contains(part), "{part}");
        }
        assert!(take(&registry.replace("Type: region", "Type: place")).is_err());
        assert!(take("File-Date: 2026-12-29\n").is_err());
    }
}
