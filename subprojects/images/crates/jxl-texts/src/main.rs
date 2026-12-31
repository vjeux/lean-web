//! The tables of numbers of JPEG XL's text (ISO/IEC 18181-1), as Lean (spec 066 FR16).
#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use codecs_notation::markdown::{Kind, Section};
use codecs_notation::pdfs::{self, How};
use versions::{DEFAULT_SET, VersionSet, Versions};

const LEAN: &str = "subprojects/images/lean/JpegXl/Gen";

/// How a table of numbers is written in Lean.
#[derive(Clone, Copy, PartialEq)]
enum Of {
    Nats,
    Reals,
    Pairs,
    Triples,
    Rows,
}

/// A table that a clause writes in braces, by the words in front of it.
struct Braces {
    clause: &'static str,
    before: &'static str,
    name: &'static str,
    of: Of,
    /// How many entries the text says that it has.
    count: usize,
    says: &'static str,
}

const BRACES: &[Braces] = &[
    Braces {
        clause: "C.3.3",
        before: "kSpecialDistances[120][2] =",
        name: "kSpecialDistances",
        of: Of::Pairs,
        count: 120,
        says: "The distances that LZ77 says in a short way: so many samples to the left, or to the right where it is negative, and so many rows up.",
    },
    Braces {
        clause: "H.6.4",
        before: "kDeltaPalette[72][3] =",
        name: "kDeltaPalette",
        of: Of::Triples,
        count: 72,
        says: "The differences that a palette has without being told them.",
    },
    Braces {
        clause: "I.2.2",
        before: "if (u(1)) block_ctx_map =",
        name: "blockContexts",
        of: Of::Nats,
        count: 39,
        says: "The contexts of blocks where a frame has none of its own.",
    },
    Braces {
        clause: "I.2.4",
        before: "freqs =",
        name: "frequencies",
        of: Of::Reals,
        count: 16,
        says: "How far each coefficient of an AFV transform is from the first one.",
    },
    Braces {
        clause: "I.4",
        before: "CoeffFreqContext[64] =",
        name: "coefficientPlaces",
        of: Of::Nats,
        count: 64,
        says: "`CoeffFreqContext`",
    },
    Braces {
        clause: "I.4",
        before: "CoeffNumNonzeroContext[64] =",
        name: "coefficientCounts",
        of: Of::Nats,
        count: 64,
        says: "`CoeffNumNonzeroContext`",
    },
    Braces {
        clause: "I.9.8",
        before: "AFVBasis[16][16] =",
        name: "afvBasis",
        of: Of::Rows,
        count: 16,
        says: "`AFVBasis`, a row for each coefficient, with a number for each of the 16 samples.",
    },
    Braces {
        clause: "K.2",
        before: "d_up2 =",
        name: "upsampling2",
        of: Of::Reals,
        count: 15,
        says: "The weights for twice as many samples across and down.",
    },
    Braces {
        clause: "K.2",
        before: "d_up4 =",
        name: "upsampling4",
        of: Of::Reals,
        count: 55,
        says: "The weights for four times as many.",
    },
    Braces {
        clause: "K.2",
        before: "d_up8 =",
        name: "upsampling8",
        of: Of::Reals,
        count: 210,
        says: "The weights for eight times as many.",
    },
];

/// A number as the text writes it, or a list of them.
#[derive(Clone, Debug, PartialEq)]
enum Value {
    Number(String),
    Name(String),
    List(Vec<Value>),
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("jxl-texts: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[&str]) -> Result<bool> {
    let versions = Versions::load(Path::new("."))?;
    let sections = read(&versions.set(DEFAULT_SET)?)?;
    let files = || generated::files([("Tables.lean".to_string(), lean(&sections)?)]);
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
        ["show", clauses @ ..] => {
            for own in sections.iter().filter(|own| clauses.is_empty() || clauses.contains(&&*own.number)) {
                println!("## {} {}", own.number, own.title);
                own.blocks.iter().for_each(|block| println!("[{:?}] {}", block.kind, block.source));
            }
            Ok(true)
        }
        _ => bail!("the commands are `gen [--check]` and `show [<clause> …]`"),
    }
}

fn read(set: &VersionSet) -> Result<Vec<Section>> {
    let path = set.directory("iso18181-1")?.join("iso18181-1.pdf");
    pdfs::read(&path, "", How::Tagged, &pdfs::names(set)?)
}

/// All that a clause says, with one space for all that is empty, and with the minus of a keyboard.
fn words(sections: &[Section], clause: &str) -> Result<String> {
    let own =
        sections.iter().find(|own| own.number == clause).with_context(|| format!("no clause {clause}"))?;
    let all: Vec<&str> =
        own.blocks.iter().filter(|block| block.kind != Kind::Heading).map(|block| &*block.source).collect();
    Ok(plain(&all.join("\n")))
}

fn plain(text: &str) -> String {
    text.replace('−', "-").split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The list in braces behind some words.
fn behind(text: &str, before: &str) -> Result<Value> {
    ensure!(text.matches(before).count() == 1, "`{before}` isn't there once");
    let rest = &text[text.find(before).unwrap_or_default() + before.len()..];
    let (value, _) = value(rest).with_context(|| format!("behind `{before}`"))?;
    ensure!(matches!(value, Value::List(_)), "no list behind `{before}`");
    Ok(value)
}

/// The value at the beginning of a text, and what follows it.
fn value(text: &str) -> Result<(Value, &str)> {
    let mut rest = text.trim_start();
    if let Some(inside) = rest.strip_prefix('{') {
        let mut all = Vec::new();
        rest = inside.trim_start();
        // A comma can stand behind the last value, too.
        loop {
            if let Some(behind) = rest.strip_prefix('}') {
                return Ok((Value::List(all), behind));
            }
            let (own, behind) = value(rest)?;
            all.push(own);
            rest = behind.trim_start();
            if let Some(behind) = rest.strip_prefix(',') {
                rest = behind.trim_start();
            } else {
                ensure!(rest.starts_with('}'), "neither a comma nor the end: `{}`", start(rest));
            }
        }
    }
    let end = rest.find(|c: char| !(c.is_ascii_alphanumeric() || "-._".contains(c))).unwrap_or(rest.len());
    let own = &rest[..end];
    let digits = own.strip_prefix('-').unwrap_or(own);
    if digits.starts_with(|c: char| c.is_ascii_digit()) {
        ensure!(
            digits.chars().all(|c| c.is_ascii_digit() || c == '.') && digits.matches('.').count() < 2,
            "`{own}` is no number"
        );
        return Ok((Value::Number(own.to_string()), &rest[end..]));
    }
    ensure!(!own.is_empty(), "no value: `{}`", start(rest));
    Ok((Value::Name(own.to_string()), &rest[end..]))
}

fn start(text: &str) -> String {
    text.chars().take(30).collect()
}

/// The entries of a table, in Lean.
fn entries(value: &Value, of: Of) -> Result<Vec<String>> {
    let Value::List(all) = value else { bail!("no list") };
    all.iter().map(|own| entry(own, of)).collect()
}

fn entry(value: &Value, of: Of) -> Result<String> {
    Ok(match (value, of) {
        (Value::Number(n), Of::Nats | Of::Pairs | Of::Triples) => {
            ensure!(!n.contains('.') && (of != Of::Nats || !n.starts_with('-')), "`{n}` is no whole number");
            n.clone()
        }
        (Value::Number(n), Of::Reals) => n.clone(),
        // A row of one number is written without its own braces.
        (Value::Number(n), Of::Rows) => format!("#[{n}]"),
        (Value::List(all), Of::Pairs | Of::Triples) => {
            ensure!(all.len() == if of == Of::Pairs { 2 } else { 3 }, "{} numbers", all.len());
            format!("({})", all.iter().map(|own| entry(own, of)).collect::<Result<Vec<_>>>()?.join(", "))
        }
        (Value::List(all), Of::Rows) => format!(
            "#[{}]",
            all.iter().map(|own| entry(own, Of::Reals)).collect::<Result<Vec<_>>>()?.join(", ")
        ),
        _ => bail!("another shape: {value:?}"),
    })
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

/// One of the 17 rows of Table I.6.
struct Default {
    selects: String,
    mode: String,
    dct: Value,
    params: Value,
}

/// The rows of Table I.6, with the numbers of the names that the text behind it explains.
fn defaults(sections: &[Section]) -> Result<Vec<Default>> {
    let own = sections.iter().find(|own| own.number == "I.2.5").context("no clause I.2.5")?;
    let table = own.blocks.iter().find(|block| block.kind == Kind::Table).context("no table in I.2.5")?;
    let text = words(sections, "I.2.5")?;
    let mut names = Vec::new();
    for name in ["dct4x8_params", "dct4x4_params"] {
        names.push((name, behind(&text, &format!("{name} is"))?));
    }
    for (name, before) in
        [("SeqA", "SeqA is the sequence"), ("SeqB", "SeqB is the sequence"), ("SeqC", "SeqC is the sequence")]
    {
        ensure!(text.matches(before).count() == 1, "`{before}` isn't there once");
        let rest = &text[text.find(before).unwrap_or_default() + before.len()..];
        let end = rest.find(['S', 'F', ';']).context("a sequence without its end")?;
        let numbers = rest[..end].trim().trim_end_matches(['.', ',', ' ']);
        names.push((name, behind(&format!("= {{ {numbers} }}"), "=")?));
    }
    let known = |own: &Value| match own {
        Value::Name(name) => names.iter().find(|(own, _)| own == name).map(|(_, value)| value.clone()),
        _ => None,
    };
    // A sequence is part of the list that names it.
    let spread = |own: Value| -> Result<Value> {
        let Value::List(rows) = own else { bail!("no list") };
        let rows = rows.into_iter().map(|row| match row {
            Value::List(all) => Ok(Value::List(
                all.into_iter()
                    .flat_map(|own| match known(&own) {
                        Some(Value::List(more)) => more,
                        _ => vec![own],
                    })
                    .collect(),
            )),
            own => Ok(own),
        });
        Ok(Value::List(rows.collect::<Result<_>>()?))
    };
    let mut out = Vec::new();
    for line in table.source.lines().skip(1).filter(|line| line.starts_with('|')) {
        let cells: Vec<String> = line.trim_matches('|').split('|').map(plain).collect();
        let [selects, mode, numbers] = &cells[..] else { bail!("{} cells in Table I.6", cells.len()) };
        let (dct, rest) = value(numbers)?;
        let (params, rest) = value(rest.trim_start().strip_prefix(',').context("one value only")?)?;
        ensure!(rest.trim().is_empty(), "more than two values in Table I.6");
        out.push(Default {
            selects: selects.replace(' ', "").replace(',', ", "),
            mode: mode.clone(),
            dct: spread(known(&dct).unwrap_or(dct))?,
            params: spread(params)?,
        });
    }
    ensure!(out.len() == 17, "{} rows in Table I.6", out.len());
    Ok(out)
}

/// The column of defaults of a table that says what a bundle has, by the names of its fields.
fn column(sections: &[Section], clause: &str) -> Result<Vec<(String, String)>> {
    let own =
        sections.iter().find(|own| own.number == clause).with_context(|| format!("no clause {clause}"))?;
    let table = own.blocks.iter().find(|block| block.kind == Kind::Table).context("no table")?;
    let mut out = Vec::new();
    for line in table.source.lines().skip(1).filter(|line| line.starts_with('|')) {
        let cells: Vec<String> = line.trim_matches('|').split('|').map(plain).collect();
        let [_, kind, default, name] = &cells[..] else {
            bail!("{} cells in the table of {clause}", cells.len())
        };
        if kind == "F16()" && !default.starts_with('{') {
            // Three of them are written as what they are less than 1, and one as a quotient.
            out.push((
                name.clone(),
                default
                    .replace("1-", "1 - ")
                    .replace('/', " / ")
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" "),
            ));
        }
    }
    Ok(out)
}

fn lean(sections: &[Section]) -> Result<String> {
    let mut out = String::from(
        "/-!\n# The numbers of ISO/IEC 18181-1\n\nWritten by `cargo xtask gen` from the text. Do not edit.\n-/\n\nnamespace JpegXl.Gen\n",
    );
    for own in BRACES {
        let value = behind(&words(sections, own.clause)?, own.before).with_context(|| own.clause)?;
        let all = entries(&value, own.of).with_context(|| own.name)?;
        ensure!(all.len() == own.count, "{} has {} entries and not {}", own.name, all.len(), own.count);
        let kind = match own.of {
            Of::Nats => "Nat",
            Of::Reals => "Float",
            Of::Pairs => "(Int × Int)",
            Of::Triples => "(Int × Int × Int)",
            Of::Rows => "(Array Float)",
        };
        write!(
            out,
            "\n/-- {} ({}) -/\ndef {} : Array {kind} := #[{}]\n",
            own.says,
            own.clause,
            own.name,
            lines(&all)
        )?;
    }
    out.push_str("\n/-- How the weights of a transform are said: its name in Table I.5, `dct_params` and `params`. -/\nstructure Weights where\n  mode : String\n  dct : Array (Array Float)\n  params : Array (Array Float)\nderiving Inhabited\n");
    out.push_str("\n/-- The weights of each kind of transform where a frame has none of its own (Table I.6). -/\ndef defaultWeights : Array Weights := #[\n");
    let all = defaults(sections)?;
    for (at, own) in all.iter().enumerate() {
        let rows = |value: &Value| -> Result<String> {
            Ok(format!("#[{}]", lines(&entries(value, Of::Rows)?).replace('\n', "\n    ")))
        };
        let end = if at + 1 < all.len() { "," } else { "]" };
        writeln!(
            out,
            "  -- {}\n  {{ mode := \"{}\", dct := {}, params := {} }}{end}",
            own.selects,
            own.mode,
            rows(&own.dct)?,
            rows(&own.params)?
        )?;
    }
    for (clause, name, says, count) in [
        (
            "L.2.1",
            "opsin",
            "The numbers that go from XYB back to light, where a file has none of its own",
            16,
        ),
        ("J.1", "restoration", "The numbers of the two filters", 11),
        ("G.1.2", "lowFrequency", "By how much the three channels of low frequencies are divided", 3),
    ] {
        let all = column(sections, clause)?;
        ensure!(all.len() == count, "{} numbers in the table of {clause}, and not {count}", all.len());
        write!(out, "\n/-! {says} ({clause}). -/\n\nnamespace {name}\n\n")?;
        for (field, default) in all {
            writeln!(out, "def {field} : Float := {default}")?;
        }
        write!(out, "\nend {name}\n")?;
    }
    out.push_str("\nend JpegXl.Gen\n");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR16: a list has every value that stands in its braces, and what is no value is refused.
    #[test]
    fn lists_are_read_whole() {
        let number = |own: &str| Value::Number(own.into());
        assert_eq!(
            behind("a = {{1, -2}, {0.5,},}; b", "a =").unwrap(),
            Value::List(vec![Value::List(vec![number("1"), number("-2")]), Value::List(vec![number("0.5")])])
        );
        for wrong in
            ["a = 1", "a = {1 2}", "a = {1, }}x", "a = {1.2.3}", "a = {1", "a = {%}", "a = {1} a = {2}"]
        {
            let own = behind(wrong, "a =");
            assert!(if wrong.contains("}}") { own.is_ok() } else { own.is_err() }, "{wrong}");
        }
    }

    /// spec 066 FR16: an entry of another shape than the table's is refused.
    #[test]
    fn entries_have_the_shape_of_their_table() {
        let list = |text: &str| value(text).unwrap().0;
        assert_eq!(entries(&list("{{1, -2}, {3, 4}}"), Of::Pairs).unwrap(), ["(1, -2)", "(3, 4)"]);
        assert_eq!(entries(&list("{{0.5, 1}}"), Of::Rows).unwrap(), ["#[0.5, 1]"]);
        for (text, of) in [
            ("{{1, 2}}", Of::Triples),
            ("{-1}", Of::Nats),
            ("{1.5}", Of::Nats),
            ("{{1, 2.5}}", Of::Pairs),
            ("{x}", Of::Reals),
        ] {
            assert!(entries(&list(text), of).is_err(), "{text}");
        }
    }
}
