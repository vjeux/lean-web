//! The tags of ICC profiles with their types, the signatures that the texts give to classes, color spaces and devices, and the tags that a profile has to have, as Lean (spec 065
//! FR14), from ICC.1:2022, which is version 4, and ICC.1:2001-04, which is version 2.
//!
//! A text writes each signature twice, as four characters and in hexadecimal digits, and the two are compared. Where they differ the characters count, and `MISPRINTS` names the place,
//! which `docs/spec-issues/icc-slips.md` tells of.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use codecs_notation::markdown::{Kind, Section};
use codecs_notation::pdfs::{self, How};
use versions::{DEFAULT_SET, VersionSet, Versions};

const LEAN: &str = "subprojects/raster/lean/Raster/Color/Icc/Gen";

/// Where the two forms of a signature differ: the input, the clause, the characters and the digits.
const MISPRINTS: &[(&str, &str, &str, &str)] = &[
    ("icc", "9.2.49", "dcpj", "64636A70"),
    ("icc", "10.3", "cicp", "636696370"),
    ("icc", "10.9", "dict", "27646963"),
    ("icc", "10.13.1", "mBA", "6D424120"),
    ("icc", "10.16.2.2", "cvst", "6D666C74"),
    ("icc", "10.21", "DN ", "444E2020"),
    ("icc-v2", "6.1.5", "YCbr ", "59436272"),
    ("icc-v2", "6.5.13", "DN ", "444E2020"),
];

/// A list of signatures, by the clause that has it.
struct List {
    clause: &'static str,
    name: &'static str,
    /// How many there are.
    count: usize,
    says: &'static str,
}

/// What is read from one text.
struct Text {
    input: &'static str,
    /// Its namespace in Lean.
    name: &'static str,
    title: &'static str,
    /// The clause whose parts are the tags, and the one whose parts are the types.
    tags: &'static str,
    types: &'static str,
    lists: &'static [List],
    /// The clauses that say which tags a profile has to have.
    required: &'static [(&'static str, &'static str)],
}

const TEXTS: &[Text] = &[
    Text {
        input: "icc",
        name: "V4",
        title: "ICC.1:2022",
        tags: "9.2",
        types: "10",
        lists: &[
            List { clause: "7.2.5", name: "classes", count: 7, says: "Classes of profiles" },
            List { clause: "7.2.6", name: "spaces", count: 25, says: "Color spaces of data" },
            List { clause: "7.2.10", name: "platforms", count: 4, says: "Platforms" },
            List {
                clause: "9.2.21",
                name: "states",
                count: 5,
                says: "What the colorimetry of a profile is of",
            },
            List {
                clause: "9.2.39",
                name: "gamuts",
                count: 1,
                says: "Gamuts that a perceptual transform is made for",
            },
            List { clause: "9.2.49", name: "technologies", count: 28, says: "Kinds of devices" },
            List { clause: "10.21", name: "units", count: 9, says: "Ways to measure a density" },
        ],
        required: &[
            ("8.2", "common"),
            ("8.3.2", "inputTables"),
            ("8.3.3", "inputMatrix"),
            ("8.3.4", "inputGray"),
            ("8.4.2", "displayTables"),
            ("8.4.3", "displayMatrix"),
            ("8.4.4", "displayGray"),
            ("8.5.2", "outputTables"),
            ("8.5.3", "outputGray"),
            ("8.6", "link"),
            ("8.7", "space"),
            ("8.8", "abstract_"),
            ("8.9", "named"),
        ],
    },
    Text {
        input: "icc-v2",
        name: "V2",
        title: "ICC.1:2001-04",
        tags: "6.4",
        types: "6.5",
        lists: &[
            List { clause: "6.1.4", name: "classes", count: 7, says: "Classes of profiles" },
            List { clause: "6.1.5", name: "spaces", count: 25, says: "Color spaces of data" },
            List { clause: "6.1.7", name: "platforms", count: 5, says: "Platforms" },
            List { clause: "6.4.44", name: "technologies", count: 22, says: "Kinds of devices" },
            List { clause: "6.5.6", name: "settings", count: 3, says: "Settings of a device" },
            List { clause: "6.5.13", name: "units", count: 9, says: "Ways to measure a density" },
        ],
        required: &[
            ("6.3.1.1", "inputGray"),
            ("6.3.1.2", "inputMatrix"),
            ("6.3.1.3", "inputTables"),
            ("6.3.2.1", "displayGray"),
            ("6.3.2.2", "displayMatrix"),
            ("6.3.3.1", "outputGray"),
            ("6.3.3.2", "outputTables"),
            ("6.3.4.1", "link"),
            ("6.3.4.2", "space"),
            ("6.3.4.3", "abstract_"),
            ("6.3.4.4", "named"),
        ],
    },
];

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("icc-texts: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[&str]) -> Result<bool> {
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let files = || {
        let one = |text: &Text| -> Result<(String, String)> {
            let sections = read(&set, text)?;
            Ok((format!("{}.lean", text.name), lean(text, &sections).with_context(|| text.title)?))
        };
        generated::files(TEXTS.iter().map(one).collect::<Result<Vec<_>>>()?)
    };
    match arguments {
        ["gen"] => {
            generated::write(Path::new(LEAN), &files()?)?;
            Ok(true)
        }
        ["gen", "--check"] => {
            let wrong = generated::check(Path::new(LEAN), &files()?)?;
            wrong.iter().for_each(|own| println!("{own}"));
            Ok(wrong.is_empty())
        }
        ["show", input, clauses @ ..] => {
            let text = TEXTS.iter().find(|text| text.input == *input).context("no such text")?;
            for own in read(&set, text)?.iter().filter(|own| clauses.contains(&&*own.number)) {
                println!("## {} {}", own.number, own.title);
                own.blocks.iter().for_each(|block| println!("[{:?}] {}", block.kind, block.source));
            }
            Ok(true)
        }
        _ => bail!("the commands are `gen [--check]` and `show <input> <clause> …`"),
    }
}

fn read(set: &VersionSet, text: &Text) -> Result<Vec<Section>> {
    pdfs::read(&set.directory(text.input)?.join("icc.pdf"), "", How::Printed, &pdfs::names(set)?)
}

/// What a clause says, with one space for all that is empty.
fn words(section: &Section) -> String {
    let all: Vec<&str> = section
        .blocks
        .iter()
        .filter(|block| block.kind != Kind::Heading)
        .map(|block| &*block.source)
        .collect();
    all.join("\n").split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The signatures of a clause in their order, each with what stands between the one before and it: characters in quotation marks, and behind them the same in hexadecimal digits with
/// an `h`, in parentheses or not.
fn signatures<'a>(input: &str, clause: &str, text: &'a str) -> Result<Vec<(String, &'a str)>> {
    const MARKS: [char; 3] = ['‘', '’', '\''];
    let mut found = Vec::new();
    let (mut from, mut at) = (0, 0);
    while let Some(open) = text[at..].find(MARKS).map(|own| at + own) {
        let inside = open + text[open..].chars().next().map_or(1, char::len_utf8);
        at = inside;
        let Some(close) = text[inside..].find(MARKS).filter(|own| *own <= 5) else { continue };
        let own = &text[inside..inside + close];
        let behind = text[inside + close..].trim_start_matches(MARKS).trim_start_matches([' ', '(']);
        let count = behind.chars().take_while(char::is_ascii_hexdigit).count();
        if count < 7 || !behind[count..].starts_with('h') {
            continue;
        }
        let digits = &behind[..count];
        let said: String = own.bytes().map(|byte| format!("{byte:02X}")).collect();
        ensure!(
            said == digits.to_uppercase() || MISPRINTS.contains(&(input, clause, own, digits)),
            "{clause}: `{own}` is {said} and not {digits}"
        );
        // A name of three letters goes with a space, and one of four has none behind it.
        found.push((format!("{:<4}", own.trim_end()), text[from..open].trim()));
        at = text.len() - behind.len() + count + 1;
        from = at;
    }
    Ok(found)
}

/// The names in a text that end with a word, in their order, each once.
fn named<'a>(text: &'a str, end: &str) -> Vec<&'a str> {
    let mut found = Vec::new();
    for word in text.split(|c: char| !c.is_ascii_alphanumeric()) {
        if word.len() > end.len() && word.ends_with(end) && !found.contains(&word) {
            found.push(word);
        }
    }
    found
}

fn lean(text: &Text, sections: &[Section]) -> Result<String> {
    let find = |clause: &str| {
        sections.iter().find(|own| own.number == clause).with_context(|| format!("no clause {clause}"))
    };
    let below = |clause: &str| {
        let start = format!("{clause}.");
        sections.iter().filter(move |own| own.number.starts_with(&start))
    };
    // The first signature of a type's clause is that of the type; where the clause has parts, it stands in the first one.
    let mut types: BTreeMap<&str, String> = BTreeMap::new();
    let mut title = "";
    for own in below(text.types) {
        if own.number.matches('.').count() == text.types.matches('.').count() + 1 {
            title = own.title.trim();
        }
        if let Some((signature, _)) = signatures(text.input, &own.number, &words(own))?.into_iter().next()
            && title.ends_with("Type")
        {
            types.entry(title).or_insert(signature);
        }
    }
    let mut out = format!(
        "/-!\n# What {} gives names to\n\nWritten by `cargo xtask gen` from the text. Do not edit.\n-/\n\nnamespace Raster.Icc.Gen.{}\n",
        text.title, text.name
    );
    let quoted = |all: &[String]| all.iter().map(|own| format!("\"{own}\"")).collect::<Vec<_>>();
    let all: Vec<String> = types.values().cloned().collect();
    write!(
        out,
        "\n/-- The types of tags ({}). -/\ndef types : List String := [{}]\n",
        text.types,
        lines(&quoted(&all))
    )?;
    let mut tags: BTreeMap<&str, String> = BTreeMap::new();
    let mut rows = Vec::new();
    for own in below(text.tags) {
        let words = words(own);
        let all = signatures(text.input, &own.number, &words)?;
        let (signature, _) = all.first().with_context(|| format!("{} has no signature", own.number))?;
        let lower = words.to_lowercase();
        let start = lower.find("tag type").with_context(|| format!("{} has no type", own.number))?;
        // The types stand in one line: up to the next sentence, which begins with another word than these.
        let said: Vec<&str> = words[start..]
            .split(' ')
            .skip(2)
            .skip_while(|word| word.ends_with(':'))
            .take_while(|word| {
                let word = word.trim_end_matches([',', 's']);
                word == "or" || types.contains_key(word)
            })
            .filter(|word| *word != "or")
            .collect();
        ensure!(!said.is_empty(), "{} has no type that is known", own.number);
        let own_types: Vec<String> =
            said.iter().filter_map(|word| types.get(word.trim_end_matches([',', 's']))).cloned().collect();
        let name = own.title.trim();
        ensure!(name.ends_with("Tag"), "{} is called {name}", own.number);
        tags.insert(name, signature.clone());
        rows.push(format!("(\"{signature}\", [{}])", quoted(&own_types).join(", ")));
    }
    write!(
        out,
        "\n/-- The tags, each with the types that it can have ({}). -/\ndef tags : List (String × List String) := [{}]\n",
        text.tags,
        lines(&rows)
    )?;
    for list in text.lists {
        let words = words(find(list.clause)?);
        let all: Vec<String> =
            signatures(text.input, list.clause, &words)?.into_iter().map(|(own, _)| own).collect();
        // The tag or the type itself comes first where the clause is one's own.
        let is_own = list.clause.starts_with(&format!("{}.", text.tags))
            || list.clause.starts_with(&format!("{}.", text.types));
        let all = &all[usize::from(is_own)..];
        ensure!(
            all.len() == list.count,
            "{}: {} {}, and not {}",
            list.clause,
            all.len(),
            list.name,
            list.count
        );
        write!(
            out,
            "\n/-- {} ({}). -/\ndef {} : List String := [{}]\n",
            list.says,
            list.clause,
            list.name,
            lines(&quoted(all))
        )?;
    }
    write!(
        out,
        "\n/-! Tags that a profile has to have, by the clauses that say so. -/\n\nnamespace Required\n"
    )?;
    for (clause, name) in text.required {
        let own = find(clause)?;
        // Version 4 has a list with a dash in front of each, and version 2 a table whose first column has them.
        let said: String = match text.input {
            "icc" => words(own)
                .split('⎯')
                .skip(1)
                .map(|item| item.split(' ').find(|word| !word.is_empty()).unwrap_or_default())
                .collect::<Vec<_>>()
                .join(" "),
            _ => {
                let words = words(own);
                let start =
                    words.find("General Description").with_context(|| format!("no table in {clause}"))?;
                let end = words[start..]
                    .find("profile copyright information")
                    .or_else(|| words[start..].find("Profile copyright information"));
                words[start..start + end.with_context(|| format!("no end of the table in {clause}"))?]
                    .to_string()
            }
        };
        let found: Vec<String> = named(&said, "Tag")
            .into_iter()
            .map(|name| tags.get(name).cloned().with_context(|| format!("{clause}: `{name}` is no tag")))
            .collect::<Result<_>>()?;
        ensure!(!found.is_empty(), "{clause} asks for no tag");
        write!(out, "\n/-- {clause} -/\ndef {name} : List String := [{}]\n", lines(&quoted(&found)))?;
    }
    write!(out, "\nend Required\n\nend Raster.Icc.Gen.{}\n", text.name)?;
    Ok(out)
}

/// Entries on lines that are not too long.
fn lines(entries: &[String]) -> String {
    let mut out = String::new();
    let mut column = 200;
    for (at, own) in entries.iter().enumerate() {
        if column + own.len() > 150 {
            out.push_str("\n  ");
            column = 2;
        } else {
            out.push(' ');
        }
        out.push_str(own);
        if at + 1 < entries.len() {
            out.push(',');
        }
        column += own.len() + 2;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 065 FR14: a signature is read with what it is for, and one whose digits say other characters is refused, unless the place is one of those that are known.
    #[test]
    fn signatures_are_compared_with_their_digits() {
        let text = "Input ‘scnr’ 73636E72h Display 'mntr' (6D6E7472h) and ‘x’ is none, nor ‘mntr’ alone; ‘XYZ ’ 58595A20h";
        let found = signatures("icc", "7.2.5", text).unwrap();
        let own = |name: &str, before: &'static str| (name.to_string(), before);
        assert_eq!(found[..2], [own("scnr", "Input"), own("mntr", "Display")]);
        assert_eq!(found[2].0, "XYZ ");
        assert!(signatures("icc", "7.2.5", "‘scnr’ 73636E73h").is_err());
        assert!(signatures("icc", "9.2.49", "‘dcpj’ 64636A70h").is_ok());
        assert!(signatures("icc", "9.2.48", "‘dcpj’ 64636A70h").is_err());
        assert_eq!(signatures("icc", "10.13.1", "‘mBA’ (6D424120h)").unwrap()[0].0, "mBA ");
    }

    /// spec 065 FR14: each tag is named once, whatever stands around its name.
    #[test]
    fn tags_are_found_by_their_end() {
        assert_eq!(named("the AToB0Tag; a BToA0Tag, and AToB0Tag. Tag", "Tag"), ["AToB0Tag", "BToA0Tag"]);
    }
}
