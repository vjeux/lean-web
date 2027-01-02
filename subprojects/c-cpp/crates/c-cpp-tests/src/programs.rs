//! The programs of `tests/programs/`. Small ones are lines of a file, `<name> | <options> | <how it ends> | <the program>`, where `⏎` stands for a line feed and `␋` for a vertical tab; `-` is for
//! no options. How a program ends is `exits 0`, with what it has written behind a colon, or the kind of a stop and the paragraph that it is about, `undefined: 6.5.7p9`. Where the text allows
//! several ends, all of them stand there with ` or ` between them, and each has to come in so many runs.
//!
//! Larger programs are files, `<name>.c`, with what they write in `<name>.out`. Their options stand in a first line, `//! <options>`.
//!
//! The options are `runs=<n>`, how often a program is run, each time with other answers to what the text leaves open, `whole` for the profile that has every annex and `least` for the one
//! that has nothing that C23 leaves to it, `ahead` for loads that take their values from stores that are still to come, `arguments=<a>,<b>`, `input=<text>`, `steps=<n>`, `signal=<number>@<step>`, `reads=<n>` and `writes=<n>` for so many bytes of
//! the input and the output that come through before there is an error, `unit=<file>` for another translation unit, a file beside this one, and `file=<file>` for any other one.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

/// A program with all of its files, and how it can end.
pub struct Program {
    /// `constraints/6.5.6p2`.
    pub id: String,
    /// By their names; the first unit is `main.c`.
    pub files: BTreeMap<String, String>,
    pub units: Vec<String>,
    pub options: Value,
    pub ends: Vec<String>,
}

/// So often a program is run that says nothing else.
const RUNS: u64 = 3;

/// The program with the signs of a line as they are in a file.
fn in_lines(text: &str) -> String {
    text.replace('⏎', "\n").replace('␋', "\x0b")
}

/// Reads the options of a program, and where files are that they name.
fn with_options(
    words: &str,
    folder: &Path,
    files: &mut BTreeMap<String, String>,
    units: &mut Vec<String>,
) -> Result<Value> {
    let mut options = json!({ "runs": RUNS });
    let mut signals = Vec::new();
    for word in words.split_whitespace().filter(|word| *word != "-") {
        let (name, value) = word.split_once('=').unwrap_or((word, ""));
        match name {
            "whole" | "least" | "ahead" => options[name] = json!(true),
            "runs" | "steps" | "reads" | "writes" => {
                options[name] = json!(value.parse::<u64>().with_context(|| format!("`{word}`"))?)
            }
            "arguments" => options[name] = json!(value.split(',').collect::<Vec<_>>()),
            "input" => options[name] = json!(in_lines(&value.replace('·', " "))),
            "signal" => {
                let (number, step) =
                    value.split_once('@').with_context(|| format!("`{word}` has no step"))?;
                signals.push(json!([number.parse::<u64>()?, step.parse::<u64>()?]));
            }
            "unit" | "file" => {
                let path = folder.join(value);
                let text =
                    fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
                files.insert(value.to_string(), text);
                if name == "unit" {
                    units.push(value.to_string());
                }
            }
            _ => bail!("`{word}` is no option"),
        }
    }
    if !signals.is_empty() {
        options["signals"] = json!(signals);
    }
    Ok(options)
}

/// The programs of a file that has one in each line.
fn of_lines(chapter: &str, path: &Path, text: &str) -> Result<Vec<Program>> {
    let folder = path.parent().context("a file is in a folder")?;
    let lines = text.lines().zip(1..).filter(|(line, _)| !line.is_empty() && !line.starts_with('#'));
    let read = |line: &str| {
        let parts: Vec<&str> = line.splitn(4, " | ").collect();
        let [name, options, ends, program] = parts[..] else {
            bail!("a line has a name, options, an end and a program")
        };
        let mut files = BTreeMap::from([("main.c".to_string(), in_lines(program) + "\n")]);
        let mut units = vec!["main.c".to_string()];
        let options = with_options(options, folder, &mut files, &mut units)?;
        let mut ends: Vec<String> = ends.split(" or ").map(in_lines).collect();
        ends.sort();
        Ok(Program { id: format!("{chapter}/{name}"), files, units, options, ends })
    };
    lines.map(|(line, number)| read(line).with_context(|| format!("{}:{number}", path.display()))).collect()
}

/// A program that is a file of its own, with what it writes beside it.
fn of_file(chapter: &str, path: &Path, text: String) -> Result<Program> {
    let folder = path.parent().context("a file is in a folder")?;
    let name = path.file_stem().and_then(|stem| stem.to_str()).context("a file has a name")?;
    let first = text.lines().next().and_then(|line| line.strip_prefix("//! ")).unwrap_or("-").to_string();
    let mut files = BTreeMap::from([("main.c".to_string(), text)]);
    let mut units = vec!["main.c".to_string()];
    let options = with_options(&first, folder, &mut files, &mut units)?;
    let end = path.with_extension("out");
    let end = fs::read_to_string(&end).with_context(|| format!("reading {}", end.display()))?;
    Ok(Program { id: format!("{chapter}/{name}"), files, units, options, ends: vec![end] })
}

/// Every program in the folder: the lines of its `.txt` files, and the files with a `.out` beside them in its directories.
pub fn read(folder: &Path) -> Result<Vec<Program>> {
    let entries = |folder: &Path| -> Result<Vec<_>> {
        let found = fs::read_dir(folder).with_context(|| format!("reading {}", folder.display()))?;
        let mut found: Vec<_> = found.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?;
        found.sort();
        Ok(found)
    };
    let mut all = Vec::new();
    for path in entries(folder)? {
        let chapter = path.file_stem().and_then(|stem| stem.to_str()).context("a file has a name")?;
        let text =
            |path: &Path| fs::read_to_string(path).with_context(|| format!("reading {}", path.display()));
        if path.is_dir() {
            for file in entries(&path)? {
                if file.extension().is_some_and(|own| own == "c") && file.with_extension("out").is_file() {
                    all.push(of_file(chapter, &file, text(&file)?)?);
                }
            }
        } else {
            all.extend(of_lines(chapter, &path, &text(&path)?)?);
        }
    }
    Ok(all)
}

/// Writes every program to a folder of its own, with how it ends in `ends.txt`.
pub fn write(folder: &Path, to: &Path) -> Result<()> {
    for program in read(folder)? {
        let own = to.join(&program.id);
        fs::create_dir_all(&own)?;
        for (name, text) in &program.files {
            let file = own.join(name);
            fs::create_dir_all(file.parent().context("a file is in a folder")?)?;
            fs::write(file, text)?;
        }
        fs::write(own.join("ends.txt"), program.ends.join("\nor\n"))?;
    }
    Ok(())
}

/// Where an end is another one than the one that should be there: of two long ones only the first line that differs.
fn differs(own: &str, wanted: &str) -> String {
    let lines = own.lines().zip(wanted.lines()).zip(1..).find(|((own, wanted), _)| own != wanted);
    match lines {
        Some(((own, wanted), number)) if wanted.len() < 300 && own.len() < 300 => {
            format!("line {number} is {own:?} in place of {wanted:?}")
        }
        _ => format!("{} lines in place of {}", own.lines().count(), wanted.lines().count()),
    }
}

/// Whether an end is the one that should be there. A `*` in that stands for any place, where the text says that a program is refused or undefined, and not by which paragraph.
fn is_one(wanted: &str, own: &str) -> bool {
    match wanted.split_once('*') {
        Some((kind @ ("refused: " | "undefined: "), rest)) => {
            own.strip_prefix(kind).is_some_and(|place| match rest {
                "" => !place.contains(','),
                _ => place.ends_with(rest),
            })
        }
        _ => own == wanted,
    }
}

/// Whether the ends of a program are the ones that it should have: all of them, and no other one.
pub fn as_expected(expected: &Value, answer: &Value) -> Verdict {
    let ends = |value: &Value| -> Vec<String> {
        let all = value.as_array().into_iter().flatten();
        all.filter_map(|end| Some(end.as_str()?.to_string())).collect()
    };
    match (answer.get("ends").map(ends), ends(expected)) {
        (None, _) => Verdict::fail("no end"),
        (Some(own), wanted)
            if own.len() == wanted.len()
                && wanted.iter().all(|wanted| own.iter().any(|own| is_one(wanted, own)))
                && own.iter().all(|own| wanted.iter().any(|wanted| is_one(wanted, own))) =>
        {
            Verdict::pass()
        }
        (Some(own), wanted) if own.len() == 1 && wanted.len() == 1 => {
            Verdict::fail(differs(&own[0], &wanted[0]))
        }
        (Some(own), wanted) => Verdict::fail(format!("{own:?} in place of {wanted:?}")),
    }
}

/// What is asked of them: every end that the text allows, and no other one.
pub struct Programs;

impl Suite for Programs {
    fn name(&self) -> &str {
        "programs"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let all = read(&inputs.own().join("programs"))?;
        ensure!(!all.is_empty(), "there is no program");
        let case = |program: Program| {
            let mut request = program.options;
            request["files"] = json!(program.files);
            request["units"] = json!(program.units);
            Case { id: program.id, request, expected: json!(program.ends) }
        };
        Ok(all.into_iter().map(case).collect())
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        as_expected(&case.expected, answer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 072 FR20: every end that the text allows, and no other one; a `*` is any place of that kind.
    #[test]
    fn ends_are_all_and_no_other() {
        let is = |wanted: Value, own: Value| as_expected(&wanted, &json!({ "ends": own })) == Verdict::pass();
        assert!(is(json!(["exits 0", "exits 1"]), json!(["exits 0", "exits 1"])));
        assert!(!is(json!(["exits 0", "exits 1"]), json!(["exits 0"])));
        assert!(!is(json!(["exits 0"]), json!(["exits 0", "exits 1"])));
        assert!(is(json!(["refused: *"]), json!(["refused: 6.7.1p1"])));
        assert!(!is(json!(["refused: *"]), json!(["undefined: 6.7.1p1"])));
        assert!(is(json!(["undefined: *, critical"]), json!(["undefined: 6.5.7p9, critical"])));
        assert!(!is(json!(["undefined: *, critical"]), json!(["undefined: 6.5.7p9, bounded"])));
        assert!(!is(json!(["undefined: *"]), json!(["undefined: 6.5.7p9, bounded"])));
        assert!(!is(json!(["refused: 6.7.1p1"]), json!(["refused: 6.7.1p10"])));
    }
}
