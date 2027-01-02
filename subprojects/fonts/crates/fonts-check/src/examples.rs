//! `fonts/examples`: the examples of the OpenType specification that have their bytes, against what the readers of
//! `subprojects/fonts/lean/` make of these bytes (spec 064 FR1, FR23).
//!
//! An example is a table with a row for each field: its bytes, what they say, and which field it is. A row without bytes
//! is the title of a structure, or of a record in one, or a correction of a Device table, whose bytes come with a later
//! row. So every row has a place. What is read there has to have the same bytes, to say the same, and to be the field that
//! the row names, in the record and with the index that it names; and an offset has to lead to the structure with the
//! title that the row has. Nothing else may be read, and every title has to be a structure that is read there.
//!
//! The examples that somebody wrote for the sentences of the pages (`written`) are cases of the same suite, `opentype/<sentence>/<number>`.
//!
//! What a page has wrong is in `CORRECTIONS`, each with why. When the page has another row there, the suite cannot run.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Cause, Inputs, Suite, Verdict};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::written;
use fonts_pages::structures;
use fonts_pages::{Page, pages, version, with_bytes, words};

/// Structures that the examples call otherwise than the captions of their tables do, with the page and the caption.
const TITLES: &[(&str, &str, &str)] = &[
    ("BASEHeader", "base", "BASE Header, version 1.0"),
    ("GDEFHeader", "gdef", "GDEF Header, version 1.0"),
    ("GPOSHeader", "gpos", "GPOS Header, version 1.0"),
    ("GSUBHeader", "gsub", "GSUB Header, version 1.0"),
    ("Header", "fvar", "Font variations header"),
    ("Vertical", "vhea", "VheaHeader, version 1.1"),
    ("JSTFHeader", "jstf", "JSTF header"),
    ("SVGHeader", "svg", "SVG Header"),
    ("ClassSequencRuleSet", "chapter2", "ClassSequenceRuleSet table"),
    ("DeviceTableFormat1", "chapter2", "Device table"),
    ("DeviceTableFormat2", "chapter2", "Device table"),
    ("PairSetTable", "gpos", "PairSet table"),
    ("SequenceLookupRecord", "chapter2", "SequenceLookup record"),
];

/// Fields and records that the examples call otherwise than the tables do, by the words that a row begins with.
const NAMES: &[(&str, &str)] = &[
    ("classFormat", "format"),
    ("coverageFormat", "format"),
    ("startGlyph", "startGlyphID"),
    ("Start", "startGlyphID"),
    ("End", "endGlyphID"),
    ("classValueArray", "classValues"),
    ("inputClassSequence", "inputSequence"),
    ("countSizePairs", "(reserved)"),
    // One table was two once, for the lookups of `GSUB` and of `GPOS` (the page of errata, 19 March 2025).
    ("gsubLookupIndices", "lookupIndices"),
    ("gposLookupIndices", "lookupIndices"),
    // In words
    ("Version", "majorVersion"),
    ("major", "majorVersion"),
    ("lookups", "lookup"),
    ("default JstfLangSys", "defJstfLangSys"),
    ("Mark Attachment Class Definition", "markAttachClassDef"),
    ("ligature glyph", "glyphArray"),
    ("first glyph", "substituteGlyphIDs"),
    ("second glyph", "substituteGlyphIDs"),
    ("third glyph", "substituteGlyphIDs"),
    ("move Y position down", "yPlacement"),
    ("value", "xAdvance"),
    ("ValueRecord", "valueRecord"),
    ("First variation axis record", "axes[0]"),
    ("Second variation axis record", "axes[1]"),
    ("First instance record", "instances[0]"),
    ("Second instance record", "instances[1]"),
    ("Third instance record", "instances[2]"),
    ("Fourth instance record", "instances[3]"),
];

/// A row that a page has wrong: how many rows are before it, what it says, what it should say, and why. Without anything
/// that it should say it should not be there.
struct Correction {
    page: &'static str,
    caption: &'static str,
    row: usize,
    says: [&'static str; 3],
    should: Option<[&'static str; 3]>,
    why: &'static str,
}

const CORRECTIONS: &[Correction] = &[
    Correction {
        page: "base",
        caption: "Example 3A",
        row: 12,
        says: ["", "BaseCoordFormat1 HorizRomanBaseCoordinateForCyrl", "BaseCoord table definition"],
        should: Some(["", "BaseCoordFormat1 HorizRomanBaseCoordForCyrl", "BaseCoord table definition"]),
        why: "the row with the offset has the other name",
    },
    Correction {
        page: "base",
        caption: "Example 7",
        row: 2,
        says: ["", "-280", "coordinate — Y value, in design units"],
        should: Some(["FEE8", "-280", "coordinate — Y value, in design units"]),
        why: "the bytes are missing",
    },
    Correction {
        page: "base",
        caption: "Example 7",
        row: 3,
        says: ["000C", "HorizMathMin deviceOffset", "Offset to Device table"],
        should: Some(["0006", "HorizMathMin CoordDeviceTable", "Offset to Device table"]),
        why: "three numbers of two bytes are before the Device table, whose title is another one",
    },
    Correction {
        page: "chapter2",
        caption: "Example 3",
        row: 14,
        says: ["0001", "1", "lookupListIndices[1], ffl, fl, ff ligature substitution Lookup"],
        should: Some(["0001", "1", "lookupListIndices[0], ffl, fl, ff ligature substitution Lookup"]),
        why: "it is the first one of this feature",
    },
    Correction {
        page: "gdef",
        caption: "Example 4: LigCaretList, LigGlyph and CaretValueFormat1 tables",
        row: 12,
        says: ["000E", "CaretFI", "caretValueOffsets[0]"],
        should: Some(["000A", "CaretFI", "caretValueOffsets[0]"]),
        why: "CaretFI is the first of the three, and 14 leads to the second",
    },
    Correction {
        page: "gdef",
        caption: "Example 4: LigCaretList, LigGlyph and CaretValueFormat1 tables",
        row: 15,
        says: ["0006", "CaretFFI1", "caretValueOffsets[0]"],
        should: Some(["000A", "CaretFFI1", "caretValueOffsets[0]"]),
        why: "CaretFFI1 is the second of the three, and 6 leads to the first",
    },
    Correction {
        page: "gpos",
        caption: "Example 9",
        row: 14,
        says: ["0289", "hamzaMarkGlyphID", "glyphArray[1]"],
        should: Some(["0289", "hamzaMarkGlyphID", "glyphArray[0]"]),
        why: "glyphCount is 1",
    },
    Correction {
        page: "gsub",
        caption: "Example 2",
        row: 6,
        says: ["", "1", "rangeCount"],
        should: Some(["0001", "1", "rangeCount"]),
        why: "the bytes are missing",
    },
    Correction {
        page: "gsub",
        caption: "Example 2",
        row: 9,
        says: ["0058", "87", "End glyph ID for numeral nine glyph"],
        should: Some(["0057", "87", "End glyph ID for numeral nine glyph"]),
        why: "87 is 0x57, and ten numerals from 78 on end there",
    },
    Correction {
        page: "gsub",
        caption: "Example 10",
        row: 2,
        says: ["0068", "ThickExitCoverage", "offset to Coverage table"],
        should: Some(["0066", "ThickExitCoverage", "offset to Coverage table"]),
        why: "without the row that should not be there it is two bytes nearer",
    },
    Correction {
        page: "gsub",
        caption: "Example 10",
        row: 4,
        says: ["0000", "null - not used", "backtrackCoverageOffsets[0]"],
        should: None,
        why: "backtrackGlyphCount is 0, so the array has no elements",
    },
    Correction {
        page: "gsub",
        caption: "Example 10",
        row: 6,
        says: ["0026", "ThickEntryCoverage", "lookaheadCoverageOffsets[0]"],
        should: Some(["0024", "ThickEntryCoverage", "lookaheadCoverageOffsets[0]"]),
        why: "without the row that should not be there it is two bytes nearer",
    },
    Correction {
        page: "jstf",
        caption: "Example 2",
        row: 5,
        says: ["50455220", "“FAR ”", "jstfLangSysTag"],
        should: Some(["46415220", "“FAR ”", "jstfLangSysTag"]),
        why: "the bytes are those of `PER `, and the tag of Persian is `FAR `",
    },
    Correction {
        page: "jstf",
        caption: "Example 3",
        row: 35,
        says: ["0035", "53", "gsubookupIndices[1]"],
        should: Some(["0035", "53", "gsubLookupIndices[1]"]),
        why: "a letter is missing",
    },
    Correction {
        page: "vhea",
        caption: "Vertical header table example",
        row: 11,
        says: ["24/4", "0", "reserved"],
        should: Some(["24/2", "0", "reserved"]),
        why: "the next number is at 26",
    },
];

pub struct Examples;

/// An example, for `judge`.
#[derive(Debug, Serialize, Deserialize)]
struct Example {
    size: usize,
    titles: Vec<Title>,
    rows: Vec<Row>,
}

/// A row that begins a structure.
#[derive(Debug, Serialize, Deserialize)]
struct Title {
    position: usize,
    /// What the example calls this one, `AFeatureList`, without the spaces that a row with an offset to it can have
    /// elsewhere.
    name: String,
}

/// A row with bytes, or a correction of a Device table.
#[derive(Debug, Serialize, Deserialize)]
struct Row {
    position: usize,
    /// Hexadecimal digits
    bytes: String,
    says: String,
    about: String,
    /// Where the structure begins that the row is in.
    structure: usize,
    /// The records that the row is in, such as `scriptRecords[1]`, the outermost first.
    records: Vec<String>,
    /// How many rows are between this one and the title of the record.
    before: usize,
}

/// A number or a tag that is read somewhere, as the Lean program says it.
#[derive(Clone, Debug, PartialEq, Deserialize)]
struct Field {
    /// `scriptRecords[1].scriptOffset`
    path: String,
    position: usize,
    size: usize,
    value: Value,
    /// Where an offset leads.
    target: Option<usize>,
}

#[derive(Debug, Deserialize)]
struct Found {
    name: String,
    start: usize,
    #[serde(default)]
    fields: Vec<Field>,
    fault: Option<String>,
}

#[derive(Debug, Deserialize)]
struct Answer {
    /// What the structures of the titles are called there.
    names: Vec<String>,
    found: Vec<Found>,
}

impl Suite for Examples {
    fn name(&self) -> &str {
        "examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let directory = inputs.directory("opentype")?;
        let (version, pages) = (version(directory)?, pages(directory)?);
        let mut left: BTreeSet<usize> = (0..CORRECTIONS.len()).collect();
        let mut cases = Vec::new();
        for page in &pages {
            for (caption, rows) in examples(page) {
                let id = format!("{version}/{}/{}", page.name, words(&caption));
                let mut rows: Vec<Option<[String; 3]>> = rows.into_iter().map(Some).collect();
                for (i, c) in CORRECTIONS.iter().enumerate() {
                    if c.page == page.name && c.caption == caption {
                        let row =
                            rows.get_mut(c.row).filter(|row| row.as_ref().is_some_and(|r| *r == c.says));
                        let row =
                            row.with_context(|| format!("{id}: row {} is another one: {}", c.row, c.why))?;
                        *row = c.should.map(|cells| cells.map(str::to_string));
                        left.remove(&i);
                    }
                }
                let rows = with_their_bytes(&caption, rows.into_iter().flatten().collect())
                    .with_context(|| format!("reading {id}"))?;
                let (request, example) =
                    case(&pages, page, &rows).with_context(|| format!("reading {id}"))?;
                cases.push(Case { id, request, expected: json!(example) });
            }
        }
        ensure!(left.is_empty(), "corrections of examples that are not there: {left:?}");
        cases.extend(written::cases(&inputs.own().join("../spec-data"), &version)?);
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if case.id.starts_with("opentype/") {
            return written::judge(case, answer);
        }
        let example = Example::deserialize(&case.expected).expect("this suite has written it");
        let answer = Answer::deserialize(answer).map_err(|why| why.to_string());
        match answer.and_then(|answer| compare(&example, &answer)) {
            Ok(()) => Verdict::pass(),
            Err(why) => Verdict::fail(why),
        }
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let version = version(inputs.directory("opentype")?)?;
        let why = "its DICTs and charstrings are not compared with its rows yet; Fonts.Cff.Test draws it";
        Ok(vec![(format!("{version}/cff2/Example-CFF2-table"), Cause::left_out(why, None))])
    }
}

/// Whether the examples of a page are cases: all but that of `CFF2`, whose DICTs and charstrings are no structures. A test in the kernel
/// draws it.
pub fn is_compared(page: &Page) -> bool {
    page.name != "cff2"
}

/// The examples of a page that are cases, as rows of three cells.
fn examples(page: &Page) -> Vec<(String, Vec<[String; 3]>)> {
    let cell = |row: &Vec<String>, i: usize| row.get(i).cloned().unwrap_or_default();
    let tables = with_bytes(page).into_iter().filter(|_| is_compared(page)).map(|at| &page.tables[at]);
    let rows = |rows: &[Vec<String>]| rows.iter().map(|row| [0, 1, 2].map(|i| cell(row, i))).collect();
    tables.map(|table| (table.caption.clone(), rows(&table.rows))).collect()
}

/// The rows of such an example with the bytes of their numbers, under its title; those of any other as they are. Each number has to be
/// where the one before it ends.
fn with_their_bytes(caption: &str, rows: Vec<[String; 3]>) -> Result<Vec<[String; 3]>> {
    let place = |cell: &str| -> Option<(usize, usize)> {
        let (at, size) = cell.split_once('/')?;
        Some((at.parse().ok()?, size.parse().ok()?))
    };
    if rows.first().is_none_or(|row| place(&row[0]).is_none()) {
        return Ok(rows);
    }
    let mut placed = vec![[String::new(), String::new(), caption.to_string()]];
    let mut end = 0;
    for [cell, says, about] in rows {
        let (at, size) = place(&cell).with_context(|| format!("`{cell}` is no place"))?;
        let number =
            said(&says).and_then(|says| says.as_i64()).with_context(|| format!("`{says}` is no number"))?;
        ensure!(at == end, "`{about}` is at {at}, and what is before it ends at {end}");
        end += size;
        placed.push([unsigned(number, size), says, about]);
    }
    Ok(placed)
}

/// What the Lean program is asked about an example, and the example with the place of every row.
fn case(pages: &[Page], own: &Page, rows: &[[String; 3]]) -> Result<(Value, Example)> {
    let (mut hex, mut starts) = (String::new(), Vec::new());
    let (mut titles, mut placed): (Vec<Title>, Vec<Row>) = (Vec::new(), Vec::new());
    let (mut records, mut before): (Vec<String>, usize) = (Vec::new(), 0);
    for [bytes, says, about] in rows {
        let position = hex.len() / 2;
        if !bytes.is_empty() || corrected_size(about).is_some() {
            let is_hex = bytes.len() % 2 == 0 && bytes.bytes().all(|b| b.is_ascii_hexdigit());
            ensure!(is_hex, "`{bytes}` is no bytes");
            placed.push(Row {
                position,
                bytes: bytes.clone(),
                says: says.clone(),
                about: about.clone(),
                structure: titles.last().context("bytes before the first title")?.position,
                records: records.clone(),
                before,
            });
            hex += bytes;
            before += 1;
            continue;
        }
        // `Coverage GlyphCoverage`, or a record: `scriptRecords[1]`
        let title = if says.is_empty() { about } else { says };
        let (kind, name) = title.split_once(' ').unwrap_or((title, ""));
        let record = own_name(title);
        if record != title || title.starts_with(char::is_lowercase) {
            // The next one of an array, or one beside it such as `valueRecord2`, is in the same records as that one.
            // Any other is inside of the one before when that has no rows of its own yet.
            let array = |record: &str| {
                record.trim_end_matches(|c: char| "[]".contains(c) || c.is_ascii_digit()).to_string()
            };
            let same = records.iter().position(|other| array(other) == array(record));
            records.truncate(same.unwrap_or(if before == 0 { records.len() } else { 0 }));
            records.push(record.to_string());
        } else {
            let (page, caption) =
                structure(pages, own, kind).with_context(|| format!("no structure is called `{title}`"))?;
            starts.push(json!([page, caption, position]));
            titles.push(Title { position, name: name.replace(' ', "") });
            records.clear();
        }
        before = 0;
    }
    let size = hex.len() / 2;
    Ok((json!({ "walk": starts, "bytes": hex }), Example { size, titles, rows: placed }))
}

/// The page and the caption of a structure by the title that an example has for it: the first word of a caption, on the
/// same page before all others.
fn structure(pages: &[Page], own: &Page, title: &str) -> Option<(String, String)> {
    if let Some((_, page, caption)) = TITLES.iter().find(|(name, ..)| *name == title) {
        return Some((page.to_string(), caption.to_string()));
    }
    std::iter::once(own).chain(pages).find_map(|page| {
        let is_it = |caption: &str| caption.split([' ', ':', '—']).next() == Some(title);
        let found = structures(page).0.into_iter().find(|table| is_it(&table.name))?;
        Some((page.name.clone(), found.name))
    })
}

/// The size in pixels that a row is about: `increase 11ppem by 1 pixel`
fn corrected_size(about: &str) -> Option<usize> {
    let about = about.to_ascii_lowercase();
    about.split_once("increase ")?.1.split_once("pp")?.0.parse().ok()
}

/// What a row begins with, or the name that the tables have for it.
fn own_name(about: &str) -> &str {
    let is_whole = |rest: &str| !rest.starts_with(|c: char| c.is_ascii_alphanumeric());
    let found = NAMES.iter().find(|(words, _)| about.strip_prefix(words).is_some_and(is_whole));
    found.map_or(about, |(_, name)| name)
}

fn compare(example: &Example, answer: &Answer) -> Result<(), String> {
    for (title, name) in example.titles.iter().zip(&answer.names) {
        let is_there = |found: &Found| found.name == *name && found.start == title.position;
        if !answer.found.iter().any(is_there) {
            return Err(format!("`{}` is not read where it begins", title.name));
        }
    }
    let mut fields: BTreeMap<usize, &Field> = BTreeMap::new();
    for found in &answer.found {
        // What is after the end of the example cannot be read, and does not have to be.
        if let Some(fault) = found.fault.as_ref().filter(|_| found.start < example.size) {
            return Err(format!("a {} cannot be read: {fault}", found.name));
        }
        for field in found.fields.iter().filter(|field| field.size > 0) {
            if fields.insert(field.position, field).is_some_and(|other| other != field) {
                return Err(format!("something is read as `{}` and as something else", field.path));
            }
        }
    }
    for row in &example.rows {
        let compared = match corrected_size(&row.about) {
            Some(size) => compare_correction(answer, row, size),
            None => Ok(()),
        };
        let compared = compared.and_then(|()| compare_row(example, &mut fields, row));
        compared.map_err(|why| format!("`{} | {} | {}`: {why}", row.bytes, row.says, row.about))?;
    }
    match fields.values().next() {
        Some(field) => Err(format!("`{}` is read, and is in no row", field.path)),
        None => Ok(()),
    }
}

/// A correction of a Device table is among all that are made of its bytes.
fn compare_correction(answer: &Answer, row: &Row, size: usize) -> Result<(), String> {
    let table = answer.found.iter().find(|found| found.start == row.structure).ok_or("no Device table")?;
    let value = |path: &str| table.fields.iter().find(|field| field.path == path).map(|field| &field.value);
    let first = value("startSize").and_then(Value::as_u64).ok_or("no first size")? as usize;
    let index = size.checked_sub(first).ok_or("a size before the first one")?;
    let is = value(&format!("deltas[{index}]")).ok_or("no correction for this size")?;
    match Some(is) == said(&row.says).as_ref() {
        true => Ok(()),
        false => Err(format!("the correction is {is}")),
    }
}

fn compare_row(example: &Example, fields: &mut BTreeMap<usize, &Field>, row: &Row) -> Result<(), String> {
    if row.bytes.is_empty() {
        return Ok(());
    }
    let field = fields.remove(&row.position).ok_or("nothing begins there")?;
    let bytes = bytes_of(field)?;
    if (bytes.len(), row.bytes.len(), field.path.as_str()) == (4, 8, "majorVersion") {
        // The two numbers of a version are one row.
        let minor = fields.remove(&(row.position + 2)).filter(|minor| minor.path == "minorVersion");
        let whole = bytes + &bytes_of(minor.ok_or("no minor version")?)?;
        let is_said = said(&row.says).and_then(|says| says.as_u64()) == u64::from_str_radix(&whole, 16).ok();
        return match whole == row.bytes && is_said {
            true => Ok(()),
            false => Err(format!("the version is {whole}")),
        };
    }
    if !bytes.eq_ignore_ascii_case(&row.bytes) {
        return Err(format!("`{}` has the bytes {bytes}", field.path));
    }
    if let Some(says) = said(&row.says).filter(|_| corrected_size(&row.about).is_none())
        && says != field.value
    {
        return Err(format!("`{}` is {}", field.path, field.value));
    }
    let is_named_in_the_source = compare_name(row, field)?;
    let Some(target) = field.target.filter(|_| field.value != 0 && !is_named_in_the_source) else {
        return Ok(());
    };
    let name = row.says.replace(' ', "");
    let titled: Vec<usize> = example.titles.iter().filter(|t| t.name == name).map(|t| t.position).collect();
    match titled.is_empty() {
        // Its table is not in the example.
        true if target >= example.size => Ok(()),
        true => Err(format!("it leads to {target}, and nothing in the example has this title")),
        false if titled.contains(&target) => Ok(()),
        false => Err(format!("it leads to {target}, where something else is")),
    }
}

/// Whether a row names the field that is read there: first in the last column, or in the one before. The answer is
/// whether it was the one before, in which most rows have what the field says.
fn compare_name(row: &Row, field: &Field) -> Result<bool, String> {
    let mut path: Vec<&str> = field.path.split('.').collect();
    let (name, index) = split_index(path.pop().unwrap_or_default());
    let mut records = row.records.iter();
    // Numbers that stand under the title of their array: `classValueArray`
    if row.records.last().is_some_and(|record| record == name) {
        return match index == Some(row.before) {
            true => Ok(false),
            false => Err(format!("`{}` has another index", field.path)),
        };
    }
    if let Some(record) = records.find(|record| !path.contains(&record.as_str())) {
        return Err(format!("`{}` is not in `{record}`", field.path));
    }
    let is_named = |words: &str| -> bool {
        let lower = words.to_ascii_lowercase();
        if let Some(rest) = lower.strip_prefix("offset to ") {
            // `offset to default LangSys table`, `offset to lookups[0] table`
            let rest = &words[words.len() - rest.len()..];
            let is_end = |word: &&str| matches!(word.trim_end_matches(','), "table" | "subtable" | "Table");
            let to: Vec<&str> = own_name(rest).split(' ').collect();
            let to = match to.iter().position(is_end) {
                Some(end) if to[end].starts_with("sub") => "subtable".to_string(),
                Some(end) => to[..end].concat(),
                None => to.concat(),
            };
            let (to, at) = split_index(&to);
            let is_index = at.is_none() || at == index;
            let own = name.trim_end_matches('s').trim_end_matches("Offset");
            return field.target.is_some() && own.eq_ignore_ascii_case(to) && is_index;
        }
        let words = own_name(words);
        let is_end = |c: char| !(c.is_ascii_alphanumeric() || "[]()".contains(c));
        let (named, at) = split_index(words.split(is_end).next().unwrap_or_default());
        named.eq_ignore_ascii_case(name) && (at.is_none() || at == index)
    };
    match (is_named(&row.about), is_named(&row.says)) {
        (true, _) => Ok(false),
        (_, true) => Ok(true),
        _ if corrected_size(&row.about).is_some() && name == "deltaValue" => Ok(true),
        _ => Err(format!("it is read as `{}`", field.path)),
    }
}

/// `glyphArray[3]`
fn split_index(name: &str) -> (&str, Option<usize>) {
    let parsed = name.strip_suffix(']').and_then(|rest| rest.split_once('['));
    match parsed.and_then(|(name, index)| Some((name, index.parse().ok()?))) {
        Some((name, index)) => (name, Some(index)),
        None => (name, None),
    }
}

/// The bytes of a field, as hexadecimal digits.
fn bytes_of(field: &Field) -> Result<String, String> {
    match &field.value {
        Value::String(tag) => Ok(tag.chars().map(|c| format!("{:02X}", c as u32)).collect()),
        value => {
            Ok(unsigned(value.as_i64().ok_or_else(|| format!("`{}` is no number", field.path))?, field.size))
        }
    }
}

/// A number in so many bytes, in two's complement.
fn unsigned(n: i64, size: usize) -> String {
    let digits = format!("{n:016X}");
    digits[digits.len() - 2 * size.min(8)..].to_string()
}

/// What a cell says, if it is a number or a tag.
fn said(says: &str) -> Option<Value> {
    let is_quote = |c: char| matches!(c, '\'' | '‘' | '’' | '“' | '”');
    if let Some(tag) = says.strip_prefix(is_quote).and_then(|rest| rest.strip_suffix(is_quote)) {
        return Some(json!(format!("{tag:4}")));
    }
    match says.strip_prefix("0x") {
        _ if says == "NULL" => Some(json!(0)),
        Some(digits) => u64::from_str_radix(digits, 16).ok().map(|n| json!(n)),
        None => says.parse::<i64>().ok().map(|n| json!(n)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fonts_pages::page;

    const PAGE: &str = "# gsub\n\n*LigatureSet table: all of a glyph*\n\n| Type | Name |\n|---|---|\n| uint16 | ligatureCount |\n| Offset16 | ligatureOffsets[ligatureCount] |\n\n\
        ## Example 1\n\n| Hex Data | Source | Comments |\n|---|---|---|\n|  | **LigatureSet** ALigatures | definition |\n| 0002 | 2 | ligatureCount |\n\
        | 0006 | AEligature | ligatureOffsets[0] |\n| 0100 | Other | offset to ligature[1] table |\n\n\
        ## Example 2\n\n| Offset/length | Value | Name |\n|---|---|---|\n| 0/4 | 0x00011000 | version |\n| 4/2 | -2 | lineGap |\n";

    /// spec 064 FR23: an example with the place of every row, and with the bytes of its numbers where it says how long they are.
    #[test]
    fn an_example_is_read() {
        let own = page("gsub", PAGE);
        let found = examples(&own);
        let (request, example) = case(std::slice::from_ref(&own), &own, &found[0].1).unwrap();
        assert_eq!(
            request,
            json!({ "walk": [["gsub", "LigatureSet table: all of a glyph", 0]], "bytes": "000200060100" })
        );
        assert_eq!((example.size, example.titles[0].name.as_str()), (6, "ALigatures"));
        assert_eq!(example.rows.iter().map(|row| row.position).collect::<Vec<_>>(), [0, 2, 4]);
        let rows = with_their_bytes("Vertical header", found[1].1.clone()).unwrap();
        let bytes: Vec<[&str; 2]> =
            rows.iter().map(|[bytes, says, _]| [bytes.as_str(), says.as_str()]).collect();
        assert_eq!(bytes, [["", ""], ["00011000", "0x00011000"], ["FFFE", "-2"]]);
        let gap = [["0/4", "1", "a"], ["6/2", "1", "b"]].map(|row| row.map(str::to_string)).to_vec();
        assert!(with_their_bytes("x", gap).is_err_and(|why| why.to_string().contains("ends at 4")));
    }

    /// spec 064 FR23: an example passes only with the bytes, the number, the name and the target of every row, and nothing else.
    #[test]
    fn a_wrong_example_fails() {
        let own = page("gsub", PAGE);
        let (_, example) = case(std::slice::from_ref(&own), &own, &examples(&own)[0].1).unwrap();
        let answer = |change: &dyn Fn(&mut Vec<Value>)| -> Result<(), String> {
            let field = |path: &str, position: usize, value: i64, target: Option<usize>| json!({ "path": path, "position": position, "size": 2, "value": value, "target": target });
            let mut fields = vec![
                field("ligatureCount", 0, 2, None),
                field("ligatureOffsets[0]", 2, 6, Some(6)),
                field("ligatureOffsets[1]", 4, 0x100, Some(0x100)),
            ];
            change(&mut fields);
            let answer = json!({ "names": ["LigatureSet"], "found": [{ "name": "LigatureSet", "start": 0, "fields": fields }] });
            compare(&example, &Answer::deserialize(&answer).unwrap())
        };
        assert_eq!(answer(&|_| {}), Ok(()));
        let why = |change: &dyn Fn(&mut Vec<Value>)| answer(change).unwrap_err();
        assert!(why(&|fields| fields[0]["value"] = json!(3)).contains("has the bytes 0003"));
        assert!(why(&|fields| fields[0]["path"] = json!("glyphCount")).contains("read as `glyphCount`"));
        assert!(why(&|fields| fields[2]["path"] = json!("ligatureOffsets[2]")).contains("read as"));
        assert!(why(&|fields| fields[1]["target"] = json!(4)).contains("leads to 4"));
        assert!(why(&|fields| fields.truncate(2)).contains("nothing begins there"));
        assert!(
            why(&|fields| fields
                .push(json!({ "path": "x", "position": 5, "size": 1, "value": 0, "target": null })))
            .contains("in no row")
        );
    }
}
