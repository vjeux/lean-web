//! The tables of Adobe's Technical Notes #5176 and #5177, the rows of `spec-data/cff/<version>/`, as Lean: the operators of DICTs and of
//! charstrings, and the strings, the encodings and the charsets that the format has built in.
//!
//! The notes are PDFs, from which no program takes these rows yet. But they say most of it twice, and what they say has to agree: an
//! operator in the table of its DICT and in the list of all codes, or in its definition and in that list, a code in decimal and in
//! hexadecimal digits, and a string by its number and by its name.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

use crate::data::Tables;

/// The names of the two files, which are also the pages in them.
pub const CFF: &str = "5176";
pub const TYPE_2: &str = "5177";

/// What the lists of codes have that is no operator.
const OTHERS: [&str; 4] = ["-Reserved-", "–Reserved–", "<numbers>", "<number>"];
/// First bytes of a DICT that no DICT's table has: of an operator with two bytes, and of numbers.
const FIRST_BYTES: [&str; 4] = ["escape", "shortint", "longint", "BCD"];
/// What the codes of masks have behind them in the definitions of these operators: the bytes that follow.
const MASK: &str = " + mask";

const WIDTH: usize = 140;

/// An operator, or the first and the last of several codes: its name, and what else the note says of it.
struct Code<'a> {
    first: u32,
    last: u32,
    name: &'a str,
    note: String,
}

/// The module with all of it, from the rows of the first note and those of the second.
pub fn module(cff: &Tables, type_2: &Tables) -> Result<String> {
    let of = |caption: &str| {
        let rows = cff.get(&(CFF.to_string(), caption.to_string()));
        rows.with_context(|| format!("#{CFF} has no `{caption}`"))
    };
    let of_charstrings = |caption: &str| {
        let rows = type_2.get(&(TYPE_2.to_string(), caption.to_string()));
        rows.with_context(|| format!("#{TYPE_2} has no `{caption}`"))
    };
    let dict = |captions: &[&str]| -> Result<Vec<Code<'_>>> {
        let rows = captions.iter().map(|caption| of(caption)).collect::<Result<Vec<_>>>()?;
        rows.into_iter().flatten().map(|row| named(row, 1)).collect()
    };
    let top = dict(&["Table 9 Top DICT Operator Entries", "Table 10 CIDFont Operator Extensions"])?;
    let private = dict(&["Table 23 Private DICT Operators"])?;
    let one = listed(of("Appendix H One-byte CFF DICT Operators")?, 0)?;
    let two = listed(of("Appendix H Two-byte CFF DICT Operators")?, 0x0C00)?;
    let set = |codes: &mut dyn Iterator<Item = &Code<'_>>| -> BTreeSet<(u32, String)> {
        codes.map(|code| (code.first, code.name.to_string())).collect()
    };
    let in_tables = set(&mut top.iter().chain(&private));
    let in_list = set(&mut one.iter().chain(&two).filter(|code| !FIRST_BYTES.contains(&code.name)));
    let other: Vec<_> = in_tables.symmetric_difference(&in_list).collect();
    ensure!(other.is_empty(), "#{CFF}: only the tables of DICTs, or only Appendix H, has {other:?}");
    let mut charstrings = listed(of_charstrings("Appendix A One-byte Type 2 Operators")?, 0)?;
    // the one that is reserved now and does nothing where it still is
    let old = of_charstrings("Appendix C Compatibility and Deprecated Operators")?;
    charstrings.extend(old.iter().map(|row| named(row, 1)).collect::<Result<Vec<_>>>()?);
    charstrings.extend(listed(of_charstrings("Appendix A Two-byte Type 2 Operators")?, 0x0C00)?);
    let mut defined = definitions(of_charstrings("4 Charstring Operators")?)?;
    for (name, own) in definitions(of_charstrings("Appendix C Definitions of Operators")?)? {
        defined.entry(name).or_default().extend(own);
    }
    let in_list = set(&mut charstrings.iter().filter(|code| !FIRST_BYTES.contains(&code.name)));
    let in_definitions = defined.keys().map(|(code, name)| (*code, name.to_string())).collect();
    let other: Vec<_> = in_list.symmetric_difference(&in_definitions).collect();
    ensure!(
        other.is_empty(),
        "#{TYPE_2}: only the definitions of operators, or only Appendix A, has {other:?}"
    );
    for code in &mut charstrings {
        if let Some(forms) = defined.get(&(code.first, code.name)) {
            code.note = [&code.note, &forms.join(" or ")].map(String::as_str).concat() + ".";
        }
    }

    let strings = strings(of("Appendix A Standard Strings")?)?;
    let mut out = HEAD.to_string();
    write_operators(
        "The operators of a Top DICT, a Font DICT and the DICT of a synthetic font in `CFF ` (#5176, Tables 9 and 10, and Appendix H).",
        "TopDict in \"#5176\" \"Tables 9 and 10\"",
        &top,
        &mut out,
    );
    write_operators(
        "The operators of a Private DICT in `CFF ` (#5176, Table 23).",
        "PrivateDict in \"#5176\" \"Table 23\"",
        &private,
        &mut out,
    );
    write_defaults(
        "What the operators of a Top DICT mean that are not there (#5176, 4 and Tables 9 and 10), but for those without a default. A boolean\nis 0 or 1.",
        "topDefaults",
        &["Table 9 Top DICT Operator Entries", "Table 10 CIDFont Operator Extensions"].map(of),
        &mut out,
    )?;
    write_defaults(
        "What the operators of a Private DICT mean that are not there (#5176, 4 and Table 23).",
        "privateDefaults",
        &[of("Table 23 Private DICT Operators")],
        &mut out,
    )?;
    out.push_str(
        "\n/-- The types of what stands before an operator of a DICT (#5176, 4, Table 6). -/\n\
         inductive Operand where\n  | number | boolean | sid | array | delta\nderiving Repr, DecidableEq\n",
    );
    write_operands(
        "What the operators of a Top DICT have before them (#5176, Tables 9 and 10).",
        "topOperands",
        &["Table 9 Top DICT Operator Entries", "Table 10 CIDFont Operator Extensions"].map(of),
        &mut out,
    )?;
    write_operands(
        "What the operators of a Private DICT have before them (#5176, Table 23).",
        "privateOperands",
        &[of("Table 23 Private DICT Operators")],
        &mut out,
    )?;
    write_operators(
        "The operators of a charstring in `CFF ` (#5177, Appendix A, and `dotsection` of Appendix C).",
        "CharString in \"#5177\" \"Appendix A\"",
        &charstrings,
        &mut out,
    );
    write_limits(of_charstrings("Appendix B Type 2 Charstring Implementation Limits")?, &mut out)?;
    write_strings(&strings, &mut out);
    for (caption, name, says) in [
        (
            "Appendix B Standard Encoding",
            "standardEncoding",
            "The Standard Encoding (#5176, Appendix B): the SID of each code.",
        ),
        (
            "Appendix B Expert Encoding",
            "expertEncoding",
            "The Expert Encoding (#5176, Appendix B): the SID of each code.",
        ),
    ] {
        let mut sids = Vec::new();
        for (at, row) in of(caption)?.iter().enumerate() {
            let [code, sid, string] = &row[..] else { bail!("{caption}: `{}`", row.join(" | ")) };
            ensure!(code.parse() == Ok(at), "{caption}: `{}` is not code {at}", row.join(" | "));
            sids.push(sid_of(sid, string, &strings).with_context(|| caption.to_string())?);
        }
        ensure!(sids.len() == 256, "{caption} has {} codes", sids.len());
        write_array(says, name, &sids, &mut out);
    }
    for (caption, name, says) in [
        ("Appendix C ISOAdobe", "isoAdobeCharset", "The charset ISOAdobe (#5176, Appendix C)"),
        ("Appendix C Expert", "expertCharset", "The charset Expert (#5176, Appendix C)"),
        ("Appendix C Expert Subset", "expertSubsetCharset", "The charset Expert Subset (#5176, Appendix C)"),
    ] {
        let mut sids = vec![0];
        for row in of(caption)? {
            sids.push(sid_of(&row[0], &row[1], &strings).with_context(|| caption.to_string())?);
        }
        ensure!(sids.iter().collect::<BTreeSet<_>>().len() == sids.len(), "{caption} has a glyph twice");
        let says =
            format!("{says}: the SID of each glyph, with `.notdef` as glyph 0, which the note doesn't show.");
        write_array(&says, name, &sids, &mut out);
    }
    out.push_str("\nend Fonts.Cff\n");
    Ok(out)
}

const HEAD: &str = "-- Written by `fonts-tables gen` from the tables of Adobe's Technical Notes #5176 and #5177, and not by hand.\n\
    import Fonts.Record\n\n/-!\n# The tables of Adobe's notes on CFF\n\nThe operators by their names, and the strings, encodings and charsets that \
    the format has built in. An operator with two bytes is\n0x0C00 with the second byte.\n-/\n\nnamespace Fonts.Cff\n";

/// `12 7` as 0x0C07, or `7`.
fn code(text: &str) -> Result<u32> {
    let number = |text: &str| text.parse::<u32>().with_context(|| format!("`{text}` is no code"));
    match text.split_once(' ') {
        Some(("12", second)) => Ok(0x0C00 + number(second)?),
        Some(_) => bail!("`{text}` is no code"),
        None => number(text),
    }
}

/// A row with a code, and the name in the cell `at`; the cells behind the name are what else the note says.
fn named(row: &[String], at: usize) -> Result<Code<'_>> {
    let (first, last) = row[0].split_once('–').unwrap_or((&row[0], &row[0]));
    let name = row.get(at).with_context(|| format!("`{}` has no name", row.join(" | ")))?;
    // what a table of a DICT has behind the name: the operands, and the default with a remark
    let note = match &row[at + 1..] {
        [operands, rest] => {
            let (default, remark) = rest.split_once(", ").unwrap_or((rest, ""));
            let default =
                if default == "–" { "No default".to_string() } else { format!("Default: {default}") };
            let remark = if remark.is_empty() { String::new() } else { format!(" ({remark})") };
            format!("Operands: {operands}. {default}{remark}.")
        }
        rest => rest.concat(),
    };
    Ok(Code { first: code(first)?, last: code(last)?, name, note })
}

/// The operators in a list of all codes from `start` on, `<decimal> | <hexadecimal> | <name>`, where each code is there once.
fn listed(rows: &[Vec<String>], start: u32) -> Result<Vec<Code<'_>>> {
    let mut found = Vec::new();
    let mut next = start;
    for row in rows {
        let own = named(row, 2)?;
        let digits = |text: &str| u32::from_str_radix(&text.replace(' ', ""), 16);
        let (first, last) = row[1].split_once('–').unwrap_or((&row[1], &row[1]));
        ensure!(
            digits(first) == Ok(own.first)
                && digits(last) == Ok(own.last)
                && own.first == next
                && own.last >= next,
            "`{}`: its numbers do not agree, or it does not follow the one before",
            row.join(" | ")
        );
        next = own.last + 1;
        if !OTHERS.contains(&own.name) {
            ensure!(own.first == own.last, "`{}` is several operators", row.join(" | "));
            found.push(own);
        }
    }
    ensure!(next == start + 0x100, "a list of codes ends before 0x{next:X}");
    Ok(found)
}

/// What the definitions of the operators of charstrings say, `<name> | <code> | <arguments> | <results>`: for each name with its code the
/// forms that it can have, `⊢ dx1 dy1 → ⊢`.
fn definitions(rows: &[Vec<String>]) -> Result<BTreeMap<(u32, &str), Vec<String>>> {
    let mut found: BTreeMap<_, Vec<String>> = BTreeMap::new();
    for row in rows {
        let [name, own, stack @ ..] = &row[..] else { bail!("`{}` is no definition", row.join(" | ")) };
        let is_mask = own.ends_with(MASK);
        let own = code(own.strip_suffix(MASK).unwrap_or(own))?;
        ensure!(
            is_mask == name.ends_with("mask") && (1..=2).contains(&stack.len()),
            "the definition of `{name}`"
        );
        let [before, after] = [0, 1].map(|at| stack.get(at).map_or("", String::as_str));
        let form = format!("{before} → {}", if after.is_empty() { "–" } else { after });
        found.entry((own, name.as_str())).or_default().push(format!("`{}`", form.trim_start()));
    }
    Ok(found)
}

/// The strings by their numbers, `<number> | <string>`.
fn strings(rows: &[Vec<String>]) -> Result<Vec<&str>> {
    for (at, row) in rows.iter().enumerate() {
        ensure!(row[0].parse() == Ok(at) && row.len() == 2, "`{}` is not string {at}", row.join(" | "));
        let is_there = rows[..at].iter().any(|other| other[1] == row[1]);
        ensure!(
            !is_there && !row[1].contains(char::is_whitespace),
            "`{}` is there twice, or has a space",
            row[1]
        );
    }
    Ok(rows.iter().map(|row| row[1].as_str()).collect())
}

/// The number of a string, which has to be the one that has this name.
fn sid_of(sid: &str, string: &str, strings: &[&str]) -> Result<usize> {
    let at: usize = sid.parse().with_context(|| format!("`{sid}` is no SID"))?;
    ensure!(strings.get(at) == Some(&string), "string {at} is not `{string}`");
    Ok(at)
}

fn write_operators(says: &str, head: &str, codes: &[Code<'_>], out: &mut String) {
    let _ = writeln!(out, "\n/-- {says} -/\ntable_of {head} where");
    for own in codes {
        if !own.note.is_empty() {
            let _ = writeln!(out, "  /-- {} -/", own.note);
        }
        // `return` is a word of Lean
        let name = if own.name == "return" { "«return»" } else { own.name };
        let _ = match own.first {
            one @ 0..0x100 => writeln!(out, "  {name} := {one}"),
            two => writeln!(out, "  {name} := 0x{two:04X}"),
        };
    }
}

/// The defaults of a DICT: for each operator whose row has one, the numbers. `false` is 0.
fn write_defaults(
    says: &str,
    name: &str,
    tables: &[Result<&Vec<Vec<String>>>],
    out: &mut String,
) -> Result<()> {
    let number = |text: &str| -> Result<String> {
        let text = text.replace('–', "-");
        let (whole, rest) = text.split_once('.').unwrap_or((&text, ""));
        let digits =
            format!("{whole}{rest}").parse::<i64>().with_context(|| format!("`{text}` is no number"))?;
        Ok(match rest.len() {
            0 => digits.to_string(),
            places => format!("mkRat {digits} {}", 10_i64.pow(places as u32)),
        })
    };
    let is_top = name.starts_with("top");
    let _ = writeln!(out, "\n/-- {says} -/\ndef {name} : List (Nat × Array Rat) := [");
    let mut rows = Vec::new();
    for table in tables {
        let table = table.as_ref().map_err(|why| anyhow::anyhow!("{why:#}"))?;
        for row in *table {
            let [_, operator, operands, default] = &row[..] else { bail!("`{}`", row.join(" | ")) };
            let default = default.split_once(", ").map_or(default.as_str(), |(default, _)| default);
            if default == "–" {
                continue;
            }
            let own = match (operands.as_str(), default) {
                ("boolean", "0 (false)" | "false") => vec!["0".to_string()],
                ("array", all) => all.split(' ').map(number).collect::<Result<_>>()?,
                (_, one) => vec![number(one)?],
            };
            let of = if is_top { "TopDict" } else { "PrivateDict" };
            rows.push(format!("  ({of}.{operator}, #[{}])", own.join(", ")));
        }
    }
    let _ = writeln!(out, "{}]", rows.join(",\n"));
    Ok(())
}

/// The operands of each operator of a DICT, by their types: `number number` are two.
fn write_operands(
    says: &str,
    name: &str,
    tables: &[Result<&Vec<Vec<String>>>],
    out: &mut String,
) -> Result<()> {
    let _ = writeln!(out, "\n/-- {says} -/\ndef {name} : List (Nat × List Operand) := [");
    let mut rows = Vec::new();
    for table in tables {
        let table = table.as_ref().map_err(|why| anyhow::anyhow!("{why:#}"))?;
        for row in *table {
            let [_, operator, operands, _] = &row[..] else { bail!("`{}`", row.join(" | ")) };
            let own = operands.split(' ').map(|operand| match operand {
                "number" | "boolean" | "array" | "delta" => Ok(format!(".{operand}")),
                "SID" => Ok(".sid".to_string()),
                _ => bail!("`{operand}` of {operator} is no type of an operand"),
            });
            let of = if name.starts_with("top") { "TopDict" } else { "PrivateDict" };
            rows.push(format!("  ({of}.{operator}, [{}])", own.collect::<Result<Vec<_>>>()?.join(", ")));
        }
    }
    let _ = writeln!(out, "{}]", rows.join(",\n"));
    Ok(())
}

/// What the library calls the limits of the interpreter.
const LIMITS: [(&str, &str); 6] = [
    ("Argument stack", "stack"),
    ("Number of stem hints (H/V total)", "stems"),
    ("Subr nesting, stack limit", "nesting"),
    ("Charstring length", "length"),
    ("maximum (g)subrs count", "subroutines"),
    ("TransientArray elements", "transient"),
];

fn write_limits(rows: &[Vec<String>], out: &mut String) -> Result<()> {
    let _ = writeln!(
        out,
        "\n/-- How much an interpreter of charstrings has to do, and a charstring can ask for (#5177, Appendix B). -/\n\
         table_of Limit in \"#5177\" \"Appendix B\" where"
    );
    ensure!(rows.len() == LIMITS.len(), "#{TYPE_2} has {} limits", rows.len());
    for (row, (says, name)) in rows.iter().zip(LIMITS) {
        ensure!(row[1] == says, "`{}` is not the limit `{says}`", row[1]);
        let _ = writeln!(out, "  {name} \"{says}\" := {}", row[0]);
    }
    Ok(())
}

/// The strings in one text, for none has a space in it.
fn write_strings(strings: &[&str], out: &mut String) {
    let _ = writeln!(
        out,
        "\n/-- The standard strings (#5176, Appendix A), each at its number, the SID. None has a space in it. -/\n\
         def standardStrings : Array String := (\"{}\n  \".splitToList (·.isWhitespace) |>.filter (· ≠ \"\")).toArray",
        lines(strings.iter().copied(), "")
    );
}

/// Items on lines, each behind the one before and a sign.
fn lines<'a>(items: impl Iterator<Item = &'a str>, sign: &str) -> String {
    let mut out = String::new();
    let mut length = WIDTH;
    for (at, item) in items.enumerate() {
        if at > 0 {
            out.push_str(sign);
        }
        // a sign or a bracket can follow
        if length + item.chars().count() + 2 > WIDTH {
            out.push_str("\n  ");
            length = 2;
        } else {
            out.push(' ');
            length += 1;
        }
        out.push_str(item);
        length += item.chars().count() + sign.len();
    }
    out
}

fn write_array(says: &str, name: &str, numbers: &[usize], out: &mut String) {
    let numbers: Vec<String> = numbers.iter().map(usize::to_string).collect();
    let numbers = lines(numbers.iter().map(String::as_str), ",");
    let _ = writeln!(out, "\n/-- {says} -/\ndef {name} : Array Nat := #[{numbers}]");
}

#[cfg(test)]
mod tests {
    use super::*;

    const ROWS: [(&str, &str); 2] = [
        (CFF, include_str!("../../../spec-data/cff/2003-12/5176.txt")),
        (TYPE_2, include_str!("../../../spec-data/cff/2003-12/5177.txt")),
    ];

    fn made(change: impl Fn(&str, &str) -> String) -> Result<String> {
        let [cff, type_2] = ROWS.map(|(name, text)| crate::data::tables(&change(name, text)));
        module(&cff?, &type_2?)
    }

    /// spec 064 FR2, FR23: the operators, strings, encodings and charsets of the notes are Lean.
    #[test]
    fn notes_become_lean() {
        let module = made(|_, text| text.to_string()).unwrap();
        for line in [
            "  /-- Operands: number. Default: 2. -/\n  CharstringType := 0x0C06\n",
            "  /-- Operands: number. No default (Offset (self) to local subrs). -/\n  Subrs := 19\n",
            "  /-- First byte of a 2-byte operator. -/\n  escape := 12\n",
            "  «return» := 11\n",
            "  /-- `⊢ → ⊢`. -/\n  dotsection := 0x0C00\n",
            "  /-- `⊢ dx1 dy1 → ⊢`. -/\n  rmoveto := 21\n",
            "  /-- `⊢ dx1 {dya dxb}* → ⊢` or `⊢ {dxa dyb}+ → ⊢`. -/\n  hlineto := 6\n",
            "  /-- `val i → –`. -/\n  put := 0x0C14\n",
            "  stack \"Argument stack\" := 48\n",
            "  (TopDict.ROS, [.sid, .sid, .number]),\n",
            "  (TopDict.isFixedPitch, [.boolean]),\n",
            "  (PrivateDict.BlueValues, [.delta]),\n",
        ] {
            assert_eq!(module.matches(line).count(), 1, "{line}");
        }
        let items = |name: &str| {
            let own = module.split_once(&format!("def {name} :")).unwrap().1.split_once("#[").unwrap().1;
            own.split_once(']').unwrap().0.split(',').count()
        };
        let strings = module.split_once("def standardStrings").unwrap().1.split('"').nth(1).unwrap();
        assert_eq!(strings.split_whitespace().count(), 391);
        let counts = ["standardEncoding", "expertEncoding", "isoAdobeCharset"].map(items);
        assert_eq!(
            (counts, items("expertCharset"), items("expertSubsetCharset")),
            ([256, 256, 229], 166, 87)
        );
        assert!(module.lines().all(|line| line.chars().count() <= WIDTH));
    }

    /// spec 064 FR23: a slip in the rows of a note is found by what the note says a second time.
    #[test]
    fn a_slip_in_the_notes_is_found() {
        for (note, from, to) in [
            (CFF, "  12 9 | BlueScale | number", "  12 10 | BlueScale | number"),
            (CFF, "  4 | Weight | SID", "  4 | Wait | SID"),
            (CFF, "  17 | 11 | CharStrings", "  17 | 12 | CharStrings"),
            (CFF, "  12 24 | 0c 18 | -Reserved-\n", ""),
            (CFF, "  6 | BlueValues | delta", "  6 | BlueValues | deltas"),
            (CFF, "  12 39–12 255 | 0c 27–0c ff | -Reserved-", "  12 39–12 254 | 0c 27–0c fe | -Reserved-"),
            (CFF, "\n  164 | twosuperior", "\n  165 | twosuperior"),
            (CFF, "  56 | 25 | eight", "  56 | 26 | eight"),
            (CFF, "  255 | 378 | Ydieresissmall", "  254 | 378 | Ydieresissmall"),
            (TYPE_2, "  21 | 15 | rmoveto", "  21 | 16 | rmoveto"),
            (TYPE_2, "  48 | Argument stack", "  48 | Argument stacks"),
            (TYPE_2, "  21 | 15 | rmoveto", "  21 | 15 | rmove"),
            (TYPE_2, "  rmoveto | 21 |", "  rmoveto | 22 |"),
            (TYPE_2, "  return | 11 | – | –\n", ""),
            (TYPE_2, "  hintmask | 19 + mask |", "  hintmask | 19 |"),
            (TYPE_2, "  dotsection | 12 0 | ⊢ | ⊢\n", ""),
        ] {
            let slip = |name: &str, text: &str| match name == note {
                true => text.replacen(from, to, 1),
                false => text.to_string(),
            };
            assert!(ROWS.iter().any(|(name, text)| slip(name, text) != *text), "{from} is not there");
            assert!(made(slip).is_err(), "{from}");
        }
    }
}
