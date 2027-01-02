//! The examples of OpenType's sentences, `spec-data/opentype/<version>/examples.txt` (spec 006 FR17, spec 064 FR1), and the fonts that they write down.
//!
//! An example is a request as our program takes it, with its font as an object of JSON: every table that it says something of stands under its tag, and all others are those of a small font with three glyphs, of which
//! the first is the one for missing characters and the other two are `A` and `B`. Under a tag stands
//!
//! - an object with fields by their names on the pages, and 0 for a field that is not named. A count is that of its array, an offset is what stands there, and an array of records has an object for each. `is` says which
//!   structure it is where the page has several, `{"is":"CoverageFormat1",…}`;
//! - a text with the bytes of the table in hexadecimal digits;
//! - `null` for a table that the font has not;
//! - a short form for the tables that most examples have, which `short` lists.
//!
//! `glyphs` has the outlines, `axes` what `fvar` has of each axis. Programs of TrueType and of `CFF2` are written as the pages write them.
//!
//! What a sentence gives is an object with some fields of the answer, and the others are not looked at. A number with a point is right up to half of its last digit, as the pages round them. With `rule` an example asks
//! whether the font keeps a rule, by the address of its sentence, and the answer is `{"kept":true}` or `{"kept":false}`.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Verdict, examples};
use serde_json::{Map, Value, json};

use crate::engines::{sfnt, u16s, u32s};
use crate::made::words;
use crate::sentences::summed;

/// A row of a structure: its type, its name, how many there are, what an offset leads to, and the number that a version is.
#[derive(Clone, Debug)]
struct Row {
    of: String,
    name: String,
    count: Option<String>,
    to: String,
    is: Option<i64>,
}

/// What the files of the text say that a font is made of: its structures, and the codes of instructions and operators.
#[derive(Debug)]
pub struct Text {
    structures: Vec<(String, String, Vec<Row>)>,
    instructions: BTreeMap<String, i64>,
    charstring: BTreeMap<String, i64>,
    private: BTreeMap<String, i64>,
}

/// A whole number as the files write it, `0x0C24` or `12`.
fn whole(text: &str) -> Result<i64> {
    let parsed =
        text.strip_prefix("0x").map_or_else(|| text.parse(), |digits| i64::from_str_radix(digits, 16));
    parsed.with_context(|| format!("`{text}` is no number"))
}

/// The first word of a caption without what it is, `JstfPriority` of `JstfPriority table`.
fn name_of(caption: &str) -> String {
    let caption = caption.split([':', ',', '—']).next().unwrap_or_default();
    let words = caption
        .split(' ')
        .filter(|word| !matches!(word.to_lowercase().as_str(), "table" | "record" | "subtable"));
    words.collect()
}

fn size_of(kind: &str) -> Option<usize> {
    Some(match kind {
        "uint8" | "int8" => 1,
        "uint16" | "int16" | "FWORD" | "UFWORD" | "F2DOT14" | "Offset16" => 2,
        "uint24" | "Offset24" => 3,
        "uint32" | "int32" | "Fixed" | "Tag" | "Offset32" | "Version16Dot16" => 4,
        "LONGDATETIME" => 8,
        _ => return None,
    })
}

fn put(out: &mut Vec<u8>, number: i64, size: usize) {
    out.extend(&number.to_be_bytes()[8 - size..]);
}

/// A number as its type has it: fractions in their units, and a tag by its letters.
fn number_of(kind: &str, value: &Value) -> Result<i64> {
    let unit = match kind {
        "Fixed" => 65_536.0,
        "F2DOT14" => 16_384.0,
        _ => 1.0,
    };
    Ok(match value {
        Value::String(text) if kind == "Tag" => {
            format!("{text:<4}").bytes().take(4).fold(0, |all, byte| all << 8 | i64::from(byte))
        }
        Value::String(text) => whole(text)?,
        _ if unit == 1.0 => value.as_i64().with_context(|| format!("{value} is no whole number"))?,
        _ => (value.as_f64().with_context(|| format!("{value} is no number"))? * unit).round() as i64,
    })
}

pub fn bytes_of(text: &str) -> Result<Vec<u8>> {
    let text: String = text.split_whitespace().collect();
    ensure!(text.len() % 2 == 0 && text.is_ascii(), "`{text}` is no list of bytes");
    (0..text.len() / 2)
        .map(|k| {
            u8::from_str_radix(&text[2 * k..2 * k + 2], 16)
                .with_context(|| format!("`{text}` is no list of bytes"))
        })
        .collect()
}

fn list(value: &Value) -> Result<&Vec<Value>> {
    value.as_array().with_context(|| format!("{value} is no list"))
}

fn integers(value: &Value) -> Result<Vec<i64>> {
    list(value)?.iter().map(|own| own.as_i64().with_context(|| format!("{own} is no whole number"))).collect()
}

fn numbers(value: &Value) -> Result<Vec<f64>> {
    list(value)?.iter().map(|own| own.as_f64().with_context(|| format!("{own} is no number"))).collect()
}

/// What waits behind a structure for its offset: where that stands, how long it is, and the bytes.
type Waiting = Vec<(usize, usize, Vec<u8>)>;

impl Text {
    pub fn read(folder: &Path) -> Result<Text> {
        let file = |name: &str| {
            let path = folder.join(name);
            std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
        };
        let mut structures: Vec<(String, String, Vec<Row>)> = Vec::new();
        for line in file("structures.txt")?.lines().filter(|line| !line.starts_with('#') && !line.is_empty())
        {
            let cells: Vec<&str> = line.trim_start().split('|').map(str::trim).collect();
            if !line.starts_with(' ') {
                structures.push((cells[0].into(), cells[1].into(), Vec::new()));
                continue;
            }
            let (name, count) = cells[1].split_once('[').map_or((cells[1], None), |(name, count)| {
                (name, Some(count.trim_end_matches(']').to_string()))
            });
            let after =
                |mark: &str| cells[2..].iter().find_map(|cell| cell.strip_prefix(mark)).unwrap_or_default();
            let is = after("is ").split(' ').next().filter(|own| !own.is_empty()).map(whole).transpose()?;
            let rows = structures.last_mut().context("a row is under a structure")?;
            rows.2.push(Row {
                of: cells[0].into(),
                name: name.trim().into(),
                count,
                to: after("to ").into(),
                is,
            });
        }
        let codes = |text: &str, caption: &str| -> Result<BTreeMap<String, i64>> {
            let own = text.split("\n\n").find(|own| own.trim_start().starts_with(caption));
            let rows = own
                .with_context(|| format!("no `{caption}`"))?
                .lines()
                .filter_map(|line| line.strip_prefix("  "));
            rows.filter_map(|row| row.split_once(" | "))
                .map(|(code, name)| Ok((name.to_string(), whole(code)?)))
                .collect()
        };
        let all = file("numbers.txt")?;
        let mut instructions = BTreeMap::new();
        for part in file("lists.txt")?
            .split("\n\n")
            .filter(|own| own.lines().next().is_some_and(|line| line.ends_with("| instruction")))
        {
            for row in part.lines().filter_map(|line| line.strip_prefix("  ")) {
                let cells: Vec<&str> = row.split('|').map(str::trim).collect();
                instructions.insert(cells[2].to_string(), whole(cells[0])?);
            }
        }
        Ok(Text {
            structures,
            instructions,
            charstring: codes(&all, "cff2 | CharString operator summary")?,
            private: codes(&all, "cff2 | PrivateDICT operator summary")?,
        })
    }

    /// A structure by its name or caption, of a page or of the ones that all tables share.
    fn structure(&self, page: &str, name: &str) -> Option<&(String, String, Vec<Row>)> {
        let of = |page: &str| {
            let own = || self.structures.iter().filter(move |own| own.0 == page);
            own().find(|own| own.1 == name).or_else(|| own().find(|own| name_of(&own.1) == name_of(name)))
        };
        of(page).or_else(|| of("chapter2")).or_else(|| of("otvarcommonformats"))
    }

    /// What an offset leads to: what the example calls it, or the structure whose name its row has.
    fn target(&self, page: &str, to: &str, value: &Value) -> Result<&(String, String, Vec<Row>)> {
        if let Some(name) = value["is"].as_str() {
            return self.structure(page, name).with_context(|| format!("{page} has no structure `{name}`"));
        }
        let words: Vec<&str> = to.split([' ', ',']).collect();
        let found = words.iter().find_map(|word| self.structure(page, word.trim_end_matches('s')));
        found
            .or_else(|| words.iter().find_map(|word| self.structure(page, word)))
            .with_context(|| format!("`{to}` on {page} says no structure: {value} has no `is`"))
    }

    /// The bytes that an offset leads to.
    fn led(&self, page: &str, to: &str, value: &Value) -> Result<Vec<u8>> {
        match value {
            Value::String(text) => bytes_of(text),
            // the two structures that stand everywhere, by their glyphs
            Value::Array(_) if to.contains("overage") => {
                Ok(words(&[&[1, list(value)?.len() as i64][..], &integers(value)?].concat()))
            }
            Value::Array(all) if to.contains("ClassDef") || to.contains("lass definition") => {
                let mut out = vec![2, all.len() as i64];
                for own in all {
                    let [glyph, class] = integers(own)?[..] else {
                        bail!("{own} is no glyph with its class")
                    };
                    out.extend([glyph, glyph, class]);
                }
                Ok(words(&out))
            }
            Value::Array(_) => Ok(words(&integers(value)?)),
            _ => {
                let (page, _, rows) = self.target(page, to, value)?;
                self.whole(page, rows, value)
            }
        }
    }

    /// A structure with all that its offsets lead to behind it.
    fn whole(&self, page: &str, rows: &[Row], value: &Value) -> Result<Vec<u8>> {
        let (mut out, mut waiting) = (Vec::new(), Waiting::new());
        self.fields(page, rows, value, &mut out, &mut waiting)?;
        for (place, size, bytes) in waiting {
            let at = (out.len() as i64).to_be_bytes();
            out[place..place + size].copy_from_slice(&at[8 - size..]);
            out.extend(bytes);
        }
        Ok(out)
    }

    fn fields(
        &self,
        page: &str,
        rows: &[Row],
        value: &Value,
        out: &mut Vec<u8>,
        waiting: &mut Waiting,
    ) -> Result<()> {
        let own = value.as_object().with_context(|| format!("{value} is no object"))?;
        let strange = own.keys().find(|name| *name != "is" && !rows.iter().any(|row| row.name == **name));
        ensure!(strange.is_none(), "{page} has no field `{}` there", strange.map_or("", |name| name));
        // a count is that of its array, one more or one less where the page says so
        let counted = |name: &str| {
            rows.iter().find_map(|row| {
                let (count, more) = match row.count.as_deref()?.split_once(['+', '-']) {
                    Some((count, _)) if row.count.as_deref()?.contains('-') => (count.trim(), 1),
                    Some((count, _)) => (count.trim(), -1),
                    None => (row.count.as_deref()?, 0),
                };
                // the pages write some of these names in two ways
                count
                    .eq_ignore_ascii_case(name)
                    .then(|| own.get(&row.name)?.as_array().map(|all| all.len() as i64 + more))
                    .flatten()
            })
        };
        for row in rows {
            let given = own.get(&row.name);
            if let Some(count) = &row.count {
                let all = given.map(list).transpose()?.cloned().unwrap_or_default();
                // one with a length of its own is as long as that
                let most = count.parse::<usize>().unwrap_or(all.len());
                ensure!(all.len() <= most, "`{}` has {most} at most", row.name);
                for one in all.iter().chain(std::iter::repeat_n(&json!(0), most - all.len())) {
                    self.element(page, row, one, out, waiting)?;
                }
                continue;
            }
            let usual = || json!(row.is.or_else(|| counted(&row.name)).unwrap_or(0));
            self.element(page, row, &given.cloned().unwrap_or_else(usual), out, waiting)?;
        }
        Ok(())
    }

    fn element(
        &self,
        page: &str,
        row: &Row,
        value: &Value,
        out: &mut Vec<u8>,
        waiting: &mut Waiting,
    ) -> Result<()> {
        let Some(size) = size_of(&row.of) else {
            if row.of.is_empty() || row.of.starts_with('(') {
                return Ok(());
            }
            let (page, _, rows) =
                self.structure(page, &row.of).with_context(|| format!("no structure `{}`", row.of))?;
            return self.fields(page, rows, value, out, waiting);
        };
        if row.of.starts_with("Offset") && !value.is_number() && !value.is_null() {
            waiting.push((out.len(), size, self.led(page, &row.to, value)?));
            put(out, 0, size);
        } else if value.is_null() {
            put(out, 0, size);
        } else {
            put(out, number_of(&row.of, value).with_context(|| row.name.clone())?, size);
        }
        Ok(())
    }

    /// A table with the fields of its first structure, or of the one that `is` names.
    fn table(&self, page: &str, value: &Value) -> Result<Vec<u8>> {
        let own = match value["is"].as_str() {
            Some(name) => self.structure(page, name),
            None => self.structures.iter().find(|own| own.0 == page),
        };
        let (_, _, rows) = own.with_context(|| format!("no structure of {page} for {value}"))?;
        self.whole(page, rows, value)
    }

    /// A program of TrueType: names with their flags as the pages write them, `MDAP[1]`, and behind one that pushes its numbers.
    fn program(&self, text: &str) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        let mut tokens = text.split_whitespace().peekable();
        while let Some(token) = tokens.next() {
            if token.starts_with("0x") {
                put(&mut out, whole(token)?, 1);
                continue;
            }
            let (name, flags) = token
                .split_once('[')
                .map_or((token, ""), |(name, flags)| (name, flags.trim_end_matches(']')));
            let code = *self.instructions.get(name).with_context(|| format!("no instruction `{name}`"))?;
            if !name.contains("PUSH") {
                let flags = if flags.is_empty() { 0 } else { i64::from_str_radix(flags, 2)? };
                put(&mut out, code + flags, 1);
                continue;
            }
            let mut pushed = Vec::new();
            while let Some(number) = tokens.peek().and_then(|own| own.parse::<i64>().ok()) {
                pushed.push(number);
                tokens.next();
            }
            ensure!(!pushed.is_empty(), "{name} pushes nothing");
            if name.starts_with('N') {
                put(&mut out, code, 1);
                put(&mut out, pushed.len() as i64, 1);
            } else {
                ensure!(pushed.len() <= 8, "{name} pushes at most 8 numbers");
                put(&mut out, code + pushed.len() as i64 - 1, 1);
            }
            pushed.iter().for_each(|number| put(&mut out, *number, if name.ends_with('B') { 1 } else { 2 }));
        }
        Ok(out)
    }

    /// A charstring or the data of a DICT: numbers and the names of operators, and `#60` for the bytes of a mask.
    fn operators(&self, text: &str, codes: &BTreeMap<String, i64>, is_dict: bool) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        for token in text.split_whitespace() {
            if let Some(mask) = token.strip_prefix('#') {
                out.extend(bytes_of(mask)?);
            } else if let Some(&code) = codes.get(token) {
                put(&mut out, code, if code > 0xFF { 2 } else { 1 });
            } else if let Ok(number) = token.parse::<i64>() {
                match number {
                    -107..=107 => put(&mut out, number + 139, 1),
                    _ if is_dict && !(-32768..32768).contains(&number) => {
                        out.push(29);
                        put(&mut out, number, 4);
                    }
                    _ => {
                        out.push(28);
                        put(&mut out, number, 2);
                    }
                }
            } else {
                let number: f64 =
                    token.parse().ok().with_context(|| format!("no operator and no number `{token}`"))?;
                if is_dict {
                    out.push(30);
                    let digit = |c: char| match c {
                        '.' => 0xA,
                        '-' => 0xE,
                        _ => c.to_digit(10).unwrap_or(0xF) as u8,
                    };
                    let mut digits: Vec<u8> = token.chars().map(digit).collect();
                    digits.push(0xF);
                    digits.resize(digits.len().next_multiple_of(2), 0xF);
                    out.extend(digits.chunks(2).map(|two| two[0] << 4 | two[1]));
                } else {
                    out.push(255);
                    put(&mut out, (number * 65_536.0).round() as i64, 4);
                }
            }
        }
        Ok(out)
    }
}

/// Regions as the pages write them, for each axis a start, a peak and an end; and rows with a delta for each region.
fn store(regions: &Value, rows: &[Vec<i64>]) -> Result<Vec<u8>> {
    let regions: Vec<Vec<Vec<f64>>> =
        list(regions)?.iter().map(|own| list(own)?.iter().map(numbers).collect()).collect::<Result<_>>()?;
    let axes = regions.first().map_or(1, Vec::len) as i64;
    let mut list = words(&[axes, regions.len() as i64]);
    for place in regions.iter().flatten().flatten() {
        put(&mut list, (place * 16_384.0).round() as i64, 2);
    }
    let count = regions.len() as i64;
    let mut data = words(&[rows.len() as i64, count, count]);
    data.extend(words(&(0..count).collect::<Vec<_>>()));
    for row in rows {
        ensure!(row.len() == regions.len(), "{row:?} has not one delta for each region");
        data.extend(words(row));
    }
    let mut out = words(&[1]);
    u32s(&mut out, &[12]);
    u16s(&mut out, &[1]);
    u32s(&mut out, &[12 + list.len() as i64]);
    Ok([out, list, data].concat())
}

/// An INDEX of `CFF2`.
fn index(items: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    u32s(&mut out, &[items.len() as i64]);
    if items.is_empty() {
        return out;
    }
    out.push(4);
    let mut at = 1;
    u32s(&mut out, &[at]);
    for item in items {
        at += item.len() as i64;
        u32s(&mut out, &[at]);
    }
    items.iter().for_each(|item| out.extend(item));
    out
}

/// The list of values under a tag in a list of them, as tables of layout have it, behind a start.
fn tagged(rows: &[(String, Vec<u8>)]) -> Vec<u8> {
    let (mut out, mut data) = (words(&[rows.len() as i64]), Vec::new());
    let start = 2 + 6 * rows.len();
    for (tag, own) in rows {
        out.extend(format!("{tag:<4}").bytes().take(4));
        out.extend(words(&[(start + data.len()) as i64]));
        data.extend(own);
    }
    [out, data].concat()
}

impl Text {
    /// A table in a short form, and nothing for one that is written by its fields:
    /// - `name`: `[[platform, encoding, language, number, "text"], …]`, and a text that begins with `#` has its bytes;
    /// - `cmap`: `[[platform, encoding, format, {"65":1, …}], …]`, or with the bytes of a subtable in the place of its format;
    ///   in the format 8 a fifth element has words that are the first half of a character besides those of the characters themselves;
    /// - `kern`: `[[left, right, value], …]`;
    /// - `GSUB` and `GPOS`: `[["liga", "ligature", [[[1, 2], 3]]], …]`, a lookup for each, for the script under `script` or for `latn`. A fourth element is the flag. The kinds are `single` `[[from, to]]`, `multiple`
    ///   `[[from, [to, …]]]`, `alternate` the same, `ligature`, `adjust` `[[glyph, x, y, advance]]`, `pair` `[[left, right, advance]]`, `mark` `[[mark, x, y, base, x, y]]`, and a number with the subtable by its fields;
    /// - `MVAR`: `{"hasc": [20]}`, a delta for each region under `regions`, which is one from 0 to the end of the first axis;
    /// - `BASE`: `{"horizontal": {"hani": {"default": "ideo", "ideo": -120, "idtp": 880}}}`, the places of the baselines of each script, and `vertical` for the other axis;
    /// - `gvar`: `{"1": [{"peak": [1, 0], "x": [10, …], "y": […]}, …]}`, for each glyph its regions with the deltas of all its points and the four behind them, or of those that `points` names; a region that is no usual
    ///   one has `start` and `end`, too;
    /// - `HVAR`: `{"advances": [[0], [20]], "sides": [[0], [5]]}`, for each glyph;
    /// - `hdmx`: `{"16": [8, 9, 10]}`, the widths of all glyphs at a size;
    /// - `SVG `: `[[first, last, "<svg …"], …]`, a document for some glyphs;
    /// - `STAT`: `{"version": 2, "axes": [["wght", 256, 0]], "elided": 2, "values": [[1, 0, 2, 257, 400]]}`, each value with its format, its axis, its flags, its name and its numbers, and one of the format 4 with
    ///   flags, a name and pairs of an axis and a value;
    /// - `sbix`: `{"20": {"1": [x, y, "png ", "bytes"]}}`, by the size and the glyph, for 72 pixels to an inch;
    /// - `EBDT`: `{"12": {"1": [width, height, left, top, advance, "bits"]}}`, by the size and the glyph, with its `EBLC`;
    /// - `CFF2`: `{"glyphs": ["…"], "private": "…", "globals": […], "locals": […]}`, with the same regions.
    fn short(&self, tag: &str, value: &Value, font: &Value) -> Result<Option<Vec<u8>>> {
        let usual = json!([[[0, 1, 1]]]);
        let regions = font.get("regions").unwrap_or(&usual);
        Ok(Some(match (tag, value) {
            (_, Value::String(text)) if ["fpgm", "prep"].contains(&tag) => self.program(text)?,
            (_, Value::String(text)) => bytes_of(text)?,
            ("cvt ", Value::Array(_)) => words(&integers(value)?),
            ("name", Value::Array(rows)) => {
                let (mut out, mut texts) =
                    (words(&[0, rows.len() as i64, 6 + 12 * rows.len() as i64]), Vec::new());
                for row in rows {
                    let [platform, encoding, language, number, Value::String(text)] = &list(row)?[..] else {
                        bail!("{row} is no name")
                    };
                    let numbers = integers(&json!([platform, encoding, language, number]))?;
                    let text: Vec<u8> = match text.strip_prefix('#') {
                        Some(bytes) => bytes_of(bytes)?,
                        None if numbers[0] == 1 => text.bytes().collect(),
                        None => text.encode_utf16().flat_map(u16::to_be_bytes).collect(),
                    };
                    out.extend(words(&numbers));
                    out.extend(words(&[text.len() as i64, texts.len() as i64]));
                    texts.extend(text);
                }
                [out, texts].concat()
            }
            ("cmap", Value::Array(all)) => {
                let (mut out, mut data) = (words(&[0, all.len() as i64]), Vec::new());
                let start = 4 + 8 * all.len();
                for one in all {
                    let row = list(one)?;
                    let halves = row.get(4).map(integers).transpose()?.unwrap_or_default();
                    let subtable = match (&row[2], row.get(3)) {
                        (Value::String(bytes), _) => bytes_of(bytes)?,
                        (format, Some(Value::Object(own))) => {
                            mapping(format.as_i64().unwrap_or(4), own, &halves)?
                        }
                        _ => bail!("{one} is no mapping"),
                    };
                    out.extend(words(&integers(&json!(row[..2]))?));
                    u32s(&mut out, &[(start + data.len()) as i64]);
                    data.extend(subtable);
                }
                [out, data].concat()
            }
            ("kern", Value::Array(rows)) => {
                let mut out = words(&[0, 1, 0, 14 + 6 * rows.len() as i64, 1, rows.len() as i64, 0, 0, 0]);
                for row in rows {
                    out.extend(words(&integers(row)?));
                }
                out
            }
            ("MVAR", Value::Object(own)) if !own.contains_key("valueRecords") => {
                let rows: Vec<Vec<i64>> = own.values().map(integers).collect::<Result<_>>()?;
                let mut out = words(&[1, 0, 0, 8, own.len() as i64, 12 + 8 * own.len() as i64]);
                for (k, tag) in own.keys().enumerate() {
                    out.extend(format!("{tag:<4}").bytes().take(4));
                    out.extend(words(&[0, k as i64]));
                }
                [out, store(regions, &rows)?].concat()
            }
            ("BASE", Value::Object(own))
                if own.keys().any(|name| ["horizontal", "vertical"].contains(&name.as_str())) =>
            {
                let axis = |name: &str| -> Result<Vec<u8>> {
                    let Some(Value::Object(scripts)) = own.get(name) else { return Ok(Vec::new()) };
                    let mut tags: Vec<&String> = scripts
                        .values()
                        .filter_map(Value::as_object)
                        .flat_map(|own| own.keys())
                        .filter(|tag| *tag != "default")
                        .collect();
                    tags.sort();
                    tags.dedup();
                    let (mut list, mut all) = (words(&[tags.len() as i64]), Vec::new());
                    tags.iter().for_each(|tag| list.extend(format!("{tag:<4}").bytes().take(4)));
                    for (script, places) in scripts {
                        let usual =
                            tags.iter().position(|tag| places["default"] == ***tag).unwrap_or(0) as i64;
                        let start = 4 + 2 * tags.len() as i64;
                        let mut values = vec![usual, tags.len() as i64];
                        values.extend((0..tags.len() as i64).map(|k| start + 4 * k));
                        for tag in &tags {
                            values.extend([1, places[tag.as_str()].as_i64().unwrap_or(0)]);
                        }
                        all.push((script.clone(), [words(&[6, 0, 0]), words(&values)].concat()));
                    }
                    Ok([words(&[4, 4 + list.len() as i64]), list, tagged(&all)].concat())
                };
                let (one, two) = (axis("horizontal")?, axis("vertical")?);
                let at = |own: &[u8], start: usize| if own.is_empty() { 0 } else { start as i64 };
                [words(&[1, 0, at(&one, 8), at(&two, 8 + one.len())]), one, two].concat()
            }
            ("gvar", Value::Object(own)) => {
                let (axes, count) = (font["axes"].as_array().map_or(1, Vec::len), glyph_count(font));
                let (mut offsets, mut data) = (Vec::new(), Vec::new());
                for k in 0..count {
                    offsets.push(data.len() as i64);
                    if let Some(regions) = own.get(&k.to_string()) {
                        data.extend(tuples(list(regions)?, axes)?);
                        data.resize(data.len().next_multiple_of(4), 0);
                    }
                }
                offsets.push(data.len() as i64);
                let mut out = words(&[1, 0, axes as i64, 0]);
                u32s(&mut out, &[0]);
                out.extend(words(&[count as i64, 1]));
                u32s(&mut out, &[20 + 4 * offsets.len() as i64]);
                u32s(&mut out, &offsets);
                let start = out.len() as i64;
                out[8..12].copy_from_slice(&start.to_be_bytes()[4..]);
                [out, data].concat()
            }
            ("HVAR" | "VVAR", Value::Object(own)) => {
                let rows = |name: &str| -> Result<Vec<Vec<i64>>> {
                    own.get(name).map_or(Ok(Vec::new()), |all| list(all)?.iter().map(integers).collect())
                };
                let (advances, sides) = (rows("advances")?, rows("sides")?);
                let store = store(regions, &[advances.clone(), sides.clone()].concat())?;
                let head = if tag == "HVAR" { 20 } else { 24 };
                let entry = own.get("entryFormat").and_then(Value::as_i64).unwrap_or(0x1F) as u8;
                let map = |first: usize, rows: &[Vec<i64>]| -> Vec<u8> {
                    let entries = (0..rows.len()).flat_map(|k| (((first + k) & 0xFFFF) as u16).to_be_bytes());
                    [vec![0, entry], words(&[rows.len() as i64]), entries.collect()].concat()
                };
                let (one, two) = (map(0, &advances), map(advances.len(), &sides));
                let at = (head + store.len()) as i64;
                let mut out = words(&[1, 0]);
                let sides_at = if sides.is_empty() { 0 } else { at + one.len() as i64 };
                u32s(&mut out, &[head as i64, at, sides_at, 0]);
                if tag == "VVAR" {
                    u32s(&mut out, &[0]);
                }
                [out, store, one, two].concat()
            }
            ("CFF2", Value::Object(own)) => {
                let all = |name: &str| -> Result<Vec<Vec<u8>>> {
                    let texts = own.get(name).map_or(Ok(&Vec::new()).cloned(), |all| list(all).cloned())?;
                    texts
                        .iter()
                        .map(|text| {
                            self.operators(text.as_str().unwrap_or_default(), &self.charstring, false)
                        })
                        .collect()
                };
                let (glyphs, globals, locals) =
                    (index(&all("glyphs")?), index(&all("globals")?), all("locals")?);
                let text = own.get("private").and_then(Value::as_str).unwrap_or_default();
                let mut private = self.operators(text, &self.private, true)?;
                if !locals.is_empty() {
                    let size = private.len() as i64 + 6;
                    private.push(29);
                    u32s(&mut private, &[size]);
                    private.push(19);
                }
                let size = private.len() as i64;
                let long = |number: i64| {
                    let mut out = vec![29];
                    u32s(&mut out, &[number]);
                    out
                };
                let store = store(regions, &[])?;
                let has_dict = own.get("dicts").and_then(Value::as_i64) != Some(0);
                let dict = |private_at: i64| {
                    index(&vec![[long(size), long(private_at), vec![18]].concat(); usize::from(has_dict)])
                };
                let top = |glyphs: i64, dicts: i64, store: i64| {
                    [long(glyphs), vec![17], long(dicts), vec![12, 36], long(store), vec![24]].concat()
                };
                let first = 5 + top(0, 0, 0).len() + globals.len();
                let (dicts_at, store_at) = (first + glyphs.len(), first + glyphs.len() + dict(0).len());
                let private_at = store_at + 2 + store.len();
                let top = top(first as i64, dicts_at as i64, store_at as i64);
                let head = [vec![2, 0, 5], words(&[top.len() as i64])].concat();
                let locals = if locals.is_empty() { Vec::new() } else { index(&locals) };
                [
                    head,
                    top,
                    globals,
                    glyphs,
                    dict(private_at as i64),
                    words(&[store.len() as i64]),
                    store,
                    private,
                    locals,
                ]
                .concat()
            }
            ("hdmx", Value::Object(own)) => {
                let size = own.values().next().map_or(Ok(0), |own| list(own).map(Vec::len))?;
                let size = (2 + size).next_multiple_of(4);
                let mut out = words(&[0, own.len() as i64]);
                u32s(&mut out, &[size as i64]);
                for (ppem, widths) in own {
                    let widths = integers(widths)?;
                    let start = out.len();
                    put(&mut out, whole(ppem)?, 1);
                    put(&mut out, widths.iter().max().copied().unwrap_or(0), 1);
                    widths.iter().for_each(|width| put(&mut out, *width, 1));
                    out.resize(start + size, 0);
                }
                out
            }
            ("SVG ", Value::Array(all)) => {
                let mut out = words(&[0]);
                u32s(&mut out, &[10, 0]);
                out.extend(words(&[all.len() as i64]));
                let (start, mut data) = (2 + 12 * all.len(), Vec::new());
                for one in all {
                    let [first, last, Value::String(text)] = &list(one)?[..] else {
                        bail!("{one} is no document")
                    };
                    out.extend(words(&integers(&json!([first, last]))?));
                    u32s(&mut out, &[(start + data.len()) as i64, text.len() as i64]);
                    data.extend(text.bytes());
                }
                [out, data].concat()
            }
            ("STAT", Value::Object(own)) if own.contains_key("axes") => {
                let fixed = |out: &mut Vec<u8>, all: &[f64]| {
                    all.iter().for_each(|x| put(out, (x * 65_536.0).round() as i64, 4))
                };
                let axes = list(&own["axes"])?;
                let none = Vec::new();
                let values = own.get("values").map_or(Ok(&none), list)?;
                let mut tables = Vec::new();
                for value in values {
                    let row = list(value)?;
                    let format = row[0].as_i64().context("a value has a format")?;
                    let mut out = if format == 4 {
                        words(&[
                            4,
                            row.len() as i64 - 3,
                            row[1].as_i64().unwrap_or(0),
                            row[2].as_i64().unwrap_or(0),
                        ])
                    } else {
                        words(&integers(&json!(row[..4]))?)
                    };
                    if format == 4 {
                        for pair in &row[3..] {
                            out.extend(words(&[pair[0].as_i64().context("an axis")?]));
                            fixed(&mut out, &numbers(&json!([pair[1]]))?);
                        }
                    } else {
                        fixed(&mut out, &numbers(&json!(row[4..]))?);
                    }
                    tables.push(out);
                }
                let start = 20 + 8 * axes.len();
                let minor = own.get("version").and_then(Value::as_i64).unwrap_or(2);
                let mut out = words(&[1, minor, 8, axes.len() as i64]);
                u32s(&mut out, &[20]);
                out.extend(words(&[tables.len() as i64]));
                u32s(&mut out, &[start as i64]);
                out.extend(words(&[own.get("elided").and_then(Value::as_i64).unwrap_or(2)]));
                for axis in axes {
                    let [Value::String(tag), name, order] = &list(axis)?[..] else {
                        bail!("{axis} is no axis")
                    };
                    out.extend(format!("{tag:<4}").bytes().take(4));
                    out.extend(words(&integers(&json!([name, order]))?));
                }
                let mut at = 2 * tables.len();
                for own in &tables {
                    out.extend(words(&[at as i64]));
                    at += own.len();
                }
                [out, tables.concat()].concat()
            }
            ("sbix", Value::Object(own)) => {
                let mut out = words(&[1, 1]);
                u32s(&mut out, &[own.len() as i64]);
                let (start, mut strikes) = (8 + 4 * own.len(), Vec::new());
                for (ppem, glyphs) in own {
                    u32s(&mut out, &[(start + strikes.len()) as i64]);
                    let count = glyph_count(font);
                    let (mut strike, mut data) = (words(&[whole(ppem)?, 72]), Vec::new());
                    for k in 0..=count {
                        u32s(&mut strike, &[(8 + 4 * count + data.len()) as i64]);
                        let Some(row) = glyphs.get(k.to_string()).filter(|_| k < count) else { continue };
                        let [x, y, Value::String(form), Value::String(bytes)] = &list(row)?[..] else {
                            bail!("{row} is no picture")
                        };
                        data.extend(words(&integers(&json!([x, y]))?));
                        data.extend(format!("{form:<4}").bytes().take(4));
                        data.extend(bytes_of(bytes)?);
                    }
                    strikes.extend([strike, data].concat());
                }
                [out, strikes].concat()
            }
            ("EBDT" | "EBLC", Value::Object(own)) if tag == "EBDT" || !own.contains_key("bitmapSizes") => {
                bitmaps(own, tag == "EBLC")?
            }
            ("GSUB" | "GPOS", Value::Array(rules)) => {
                self.layout(rules, tag == "GPOS", font["script"].as_str().unwrap_or("latn"))?
            }
            _ => return Ok(None),
        }))
    }

    fn layout(&self, rules: &[Value], is_position: bool, script: &str) -> Result<Vec<u8>> {
        let mut features: BTreeMap<String, Vec<i64>> = BTreeMap::new();
        let mut lookups = Vec::new();
        for (k, rule) in rules.iter().enumerate() {
            let row = list(rule)?;
            let [Value::String(feature), kind, says, rest @ ..] = &row[..] else {
                bail!("{rule} is no rule")
            };
            for tag in feature.split_whitespace() {
                features.entry(tag.to_string()).or_default().push(k as i64);
            }
            let (kind, subtable) = self.rule(kind, says, is_position).with_context(|| rule.to_string())?;
            let flag = rest.first().and_then(Value::as_i64).unwrap_or(0);
            lookups.push([words(&[kind, flag, 1, 8]), subtable].concat());
        }
        let numbers: Vec<i64> = (0..features.len() as i64).collect();
        let system = words(&[&[4, 0, 0, 0xFFFF, numbers.len() as i64][..], &numbers].concat());
        let scripts = tagged(&[(script.to_string(), system)]);
        let feature = |(tag, own): (&String, &Vec<i64>)| {
            (tag.clone(), words(&[&[0, own.len() as i64][..], own].concat()))
        };
        let features = tagged(&features.iter().map(feature).collect::<Vec<_>>());
        let (mut list, mut data) = (vec![lookups.len() as i64], Vec::new());
        for own in &lookups {
            list.push((2 + 2 * lookups.len() + data.len()) as i64);
            data.extend(own);
        }
        let at = 10 + scripts.len() as i64;
        Ok([words(&[1, 0, 10, at, at + features.len() as i64]), scripts, features, words(&list), data]
            .concat())
    }

    /// The type of a lookup and its subtable.
    fn rule(&self, kind: &Value, says: &Value, is_position: bool) -> Result<(i64, Vec<u8>)> {
        let page = if is_position { "gpos" } else { "gsub" };
        let Value::String(name) = kind else {
            let kind = kind.as_i64().context("a lookup has a type")?;
            return Ok((kind, self.led(page, "", says)?));
        };
        let mut rows: Vec<&Vec<Value>> = list(says)?.iter().map(list).collect::<Result<_>>()?;
        rows.sort_by_key(|row| match &row[0] {
            Value::Array(own) => (own.first().and_then(Value::as_i64), -(own.len() as i64)),
            own => (own.as_i64(), 0),
        });
        let firsts: Vec<Value> = rows.iter().map(|row| row[0].clone()).collect();
        let field = |structure: &str, fields: Value| {
            let mut fields = fields;
            fields["is"] = json!(structure);
            self.led(page, "", &fields)
        };
        Ok(match name.as_str() {
            "single" => {
                let to: Vec<&Value> = rows.iter().map(|row| &row[1]).collect();
                (
                    1,
                    field(
                        "SingleSubstFormat2",
                        json!({"format": 2, "coverageOffset": firsts, "substituteGlyphIDs": to}),
                    )?,
                )
            }
            "multiple" | "alternate" => {
                let (kind, structure, sets, one) = match name.as_str() {
                    "multiple" => (2, "MultipleSubstFormat1", "sequenceOffsets", "substituteGlyphIDs"),
                    _ => (3, "AlternateSubstFormat1", "alternateSetOffsets", "alternateGlyphIDs"),
                };
                let own: Vec<Value> = rows.iter().map(|row| json!({one: row[1]})).collect();
                (kind, field(structure, json!({"format": 1, "coverageOffset": firsts, sets: own}))?)
            }
            "ligature" => {
                let mut sets: Vec<(i64, Vec<Value>)> = Vec::new();
                for row in rows {
                    let parts = integers(&row[0])?;
                    let own = json!({"ligatureGlyph": row[1], "componentGlyphIDs": parts[1..]});
                    match sets.last_mut().filter(|set| set.0 == parts[0]) {
                        Some(set) => set.1.push(own),
                        None => sets.push((parts[0], vec![own])),
                    }
                }
                let firsts: Vec<i64> = sets.iter().map(|set| set.0).collect();
                let own: Vec<Value> = sets.into_iter().map(|set| json!({"ligatureOffsets": set.1})).collect();
                (
                    4,
                    field(
                        "LigatureSubstFormat1",
                        json!({"format": 1, "coverageOffset": firsts, "ligatureSetOffsets": own}),
                    )?,
                )
            }
            "adjust" => {
                let values: Vec<i64> =
                    rows.iter().map(|row| integers(&json!(row[1..]))).collect::<Result<Vec<_>>>()?.concat();
                let count = rows.len() as i64;
                let coverage = self.led(page, "Coverage", &json!(firsts))?;
                (1, [words(&[2, 8 + 6 * count, 7, count]), words(&values), coverage].concat())
            }
            "pair" => {
                let mut sets: Vec<(i64, Vec<i64>)> = Vec::new();
                for row in rows {
                    let [left, right, value] = integers(&json!(row))?[..] else {
                        bail!("a pair has one value")
                    };
                    match sets.last_mut().filter(|set| set.0 == left) {
                        Some(set) => set.1.extend([right, value]),
                        None => sets.push((left, vec![right, value])),
                    }
                }
                let (mut head, mut data) = (vec![1, 0, 4, 0, sets.len() as i64], Vec::new());
                for (_, own) in &sets {
                    head.push((10 + 2 * sets.len() + data.len()) as i64);
                    data.extend(words(&[&[own.len() as i64 / 2][..], own].concat()));
                }
                head[1] = (10 + 2 * sets.len() + data.len()) as i64;
                let coverage =
                    self.led(page, "Coverage", &json!(sets.iter().map(|set| set.0).collect::<Vec<_>>()))?;
                (2, [words(&head), data, coverage].concat())
            }
            "mark" => {
                let [mark, mx, my, base, x, y] = integers(&json!(rows[0]))?[..] else {
                    bail!("a mark and a base with a point each")
                };
                let point = |x: i64, y: i64| json!({"is": "AnchorFormat1", "format": 1, "xCoordinate": x, "yCoordinate": y});
                let marks = [words(&[1, 0, 6]), self.led(page, "", &point(mx, my))?].concat();
                let bases = [words(&[1, 4]), self.led(page, "", &point(x, y))?].concat();
                let (one, two) = (
                    self.led(page, "Coverage", &json!([mark]))?,
                    self.led(page, "Coverage", &json!([base]))?,
                );
                let at = 12 + one.len() as i64 + two.len() as i64;
                (
                    4,
                    [
                        words(&[1, 12, 12 + one.len() as i64, 1, at, at + marks.len() as i64]),
                        one,
                        two,
                        marks,
                        bases,
                    ]
                    .concat(),
                )
            }
            _ => bail!("no kind of lookup is called `{name}`"),
        })
    }

    /// A request as our program takes it: with its font in hexadecimal digits, and a text by the numbers of its characters.
    fn asked(&self, request: &Value) -> Result<Value> {
        let mut request = request.clone();
        for name in ["shape", "characters", "before", "after"] {
            if let Some(text) = request.get(name).and_then(Value::as_str) {
                let one =
                    |c: char| if name == "characters" { json!([u32::from(c)]) } else { json!(u32::from(c)) };
                request[name] = text.chars().map(one).collect();
            }
        }
        if request.get("font").is_some_and(Value::is_object) {
            request["font"] = json!(hexadecimal(&self.font(&request["font"])?));
        }
        Ok(request)
    }

    /// The font that an example writes down.
    pub fn font(&self, value: &Value) -> Result<Vec<u8>> {
        let own = value.as_object().with_context(|| format!("{value} is no font"))?;
        let usual = (0..glyph_count(value))
            .map(|k| if k == 0 || k > 26 { json!({}) } else { json!({"character": 0x40 + k}) })
            .collect::<Value>();
        // or only how many there are
        let glyphs = list(own.get("glyphs").filter(|own| own.is_array()).unwrap_or(&usual))?;
        let has = |tag: &str| own.get(tag).is_some_and(|table| !table.is_null());
        let (mut glyf, mut places, mut characters) = (Vec::new(), vec![0], Map::new());
        let (mut metrics, mut down) = (Vec::new(), Vec::new());
        for (k, glyph) in glyphs.iter().enumerate() {
            glyf.extend(self.glyph(glyph).with_context(|| format!("glyph {k}"))?);
            glyf.resize(glyf.len().next_multiple_of(4), 0);
            places.push(glyf.len() as i64);
            let number = |name: &str, usual: i64| {
                glyph.get(name).map_or(Some(usual), Value::as_i64).context("a whole number")
            };
            metrics.extend([number("width", 500)?, number("side", 0)?]);
            down.extend([number("height", 1000)?, number("top", 0)?]);
            let own = match glyph.get("character") {
                Some(Value::String(text)) => text.chars().map(|c| i64::from(u32::from(c))).collect(),
                Some(Value::Array(all)) => integers(&json!(all))?,
                Some(one) => integers(&json!([one]))?,
                None => Vec::new(),
            };
            for character in own {
                characters.insert(character.to_string(), json!(k));
            }
        }
        let count = glyphs.len() as i64;
        let is_drawn = !["CFF2", "CFF ", "sbix", "CBDT"].iter().any(|tag| has(tag));
        let widest = metrics.iter().step_by(2).max().copied().unwrap_or(0);
        let is_beyond = characters.keys().any(|own| own.parse().unwrap_or(0) > 0xFFFF);
        let (encoding, format) = if is_beyond { (10, 12) } else { (1, 4) };
        // what a table has where an example says nothing, by its fields
        let usual: Vec<(&str, &str, Value)> = vec![
            (
                "OS/2",
                "os2",
                json!({
                    "is": "Version 4", "version": 4, "xAvgCharWidth": 500, "usWeightClass": 400, "usWidthClass": 5, "fsSelection": 0x40, "usFirstCharIndex": 0x41, "usLastCharIndex": 0x42,
                    "sTypoAscender": 800, "sTypoDescender": -200, "usWinAscent": 800, "usWinDescent": 200, "ulCodePageRange1": 1, "sxHeight": 500, "sCapHeight": 700, "usBreakChar": 32, "achVendID": "NONE"
                }),
            ),
            (
                "head",
                "head",
                json!({
                    "fontRevision": 1, "magicNumber": 0x5F0F_3CF5, "flags": 0, "unitsPerEm": 1000, "xMax": 1000, "yMax": 1000, "lowestRecPPEM": 8, "fontDirectionHint": 2, "indexToLocFormat": 1
                }),
            ),
            (
                "hhea",
                "hhea",
                json!({"ascender": 800, "descender": -200, "advanceWidthMax": widest, "caretSlopeRise": 1, "numberOfHMetrics": count}),
            ),
            (
                "maxp",
                "maxp",
                if is_drawn {
                    json!({
                        "is": "Version 1.0", "numGlyphs": count, "maxPoints": 64, "maxContours": 8, "maxCompositePoints": 64, "maxCompositeContours": 8, "maxZones": 2, "maxTwilightPoints": 8, "maxStorage": 8,
                        "maxFunctionDefs": 8, "maxInstructionDefs": 8, "maxStackElements": 64, "maxSizeOfInstructions": 512, "maxComponentElements": 4, "maxComponentDepth": 4
                    })
                } else {
                    json!({"is": "Version 0.5", "numGlyphs": count})
                },
            ),
            ("post", "post", json!({"is": "Header", "version": 0x0003_0000})),
        ];
        let mut tables: BTreeMap<String, Vec<u8>> = BTreeMap::new();
        for (tag, page, usual) in usual {
            let given = own.get(tag);
            if given.is_some_and(|own| own.is_null() || own.is_string()) {
                continue;
            }
            let mut fields = usual;
            for (name, own) in given.and_then(Value::as_object).into_iter().flatten() {
                fields[name] = own.clone();
            }
            tables.insert(tag.to_string(), self.table(page, &fields).with_context(|| tag.to_string())?);
        }
        tables.insert("hmtx".to_string(), words(&metrics));
        tables.insert(
            "cmap".to_string(),
            self.short("cmap", &json!([[3, encoding, format, characters]]), value)?.unwrap_or_default(),
        );
        let name = json!([
            [3, 1, 0x409, 1, "Example"],
            [3, 1, 0x409, 2, "Regular"],
            [3, 1, 0x409, 4, "Example Regular"],
            [3, 1, 0x409, 6, "Example-Regular"]
        ]);
        tables.insert("name".to_string(), self.short("name", &name, value)?.unwrap_or_default());
        if is_drawn {
            tables.insert("glyf".to_string(), glyf);
            let mut loca = Vec::new();
            u32s(&mut loca, &places);
            tables.insert("loca".to_string(), loca);
        }
        if let Some(axes) = own.get("axes") {
            tables.insert("fvar".to_string(), fvar(axes, own.get("instances"))?);
        }
        if has("vhea") {
            tables.insert("vmtx".to_string(), words(&down));
        }
        for (tag, given) in own
            .iter()
            .filter(|(tag, _)| !["glyphs", "axes", "instances", "regions", "script"].contains(&tag.as_str()))
        {
            if tables.contains_key(tag) && given.is_object() && !matches!(tag.as_str(), "cmap" | "name") {
                continue;
            }
            if given.is_null() {
                tables.remove(tag);
                continue;
            }
            let page = match tag.trim_end() {
                "OS/2" => "os2".to_string(),
                "SVG" => "svg".to_string(),
                own => own.to_lowercase(),
            };
            let bytes = match self.short(tag, given, value).with_context(|| tag.clone())? {
                Some(bytes) => bytes,
                None => self.table(&page, given).with_context(|| tag.clone())?,
            };
            tables.insert(tag.clone(), bytes);
        }
        if let Some(own) = own.get("EBDT").and_then(Value::as_object) {
            tables.insert("EBLC".to_string(), bitmaps(own, true)?);
        }
        let mut tables: Vec<(&str, Vec<u8>)> =
            tables.iter().map(|(tag, bytes)| (tag.as_str(), bytes.clone())).collect();
        Ok(summed(sfnt(&mut tables)))
    }

    /// The data of a glyph in `glyf`: `contours` with the points of each, `[x, y]` or `[x, y, "off"]`, and `program`; or `parts`, each with the fields of a component; or `bytes`.
    fn glyph(&self, glyph: &Value) -> Result<Vec<u8>> {
        if let Some(bytes) = glyph["bytes"].as_str() {
            return bytes_of(bytes);
        }
        let program = self.program(glyph["program"].as_str().unwrap_or_default())?;
        let mut head = glyph.get("box").map(integers).transpose()?;
        if let Some(parts) = glyph.get("parts") {
            let mut out = words(&[&[-1][..], &head.unwrap_or_else(|| vec![0; 4])].concat());
            let parts = list(parts)?;
            for (k, part) in parts.iter().enumerate() {
                let more = if k + 1 < parts.len() { 0x20 } else { 0 };
                let code = if program.is_empty() { 0 } else { 0x100 };
                let mut flags = part["flags"].as_i64().unwrap_or(0x0002) | 0x0001 | more | code;
                let scale = part.get("scale").map(numbers).transpose()?.unwrap_or_default();
                flags |= match scale.len() {
                    0 => 0,
                    1 => 0x08,
                    2 => 0x40,
                    _ => 0x80,
                };
                let at = part.get("at").map(integers).transpose()?.unwrap_or_else(|| vec![0, 0]);
                out.extend(words(&[
                    flags,
                    part["glyph"].as_i64().context("a part is a glyph")?,
                    at[0],
                    at[1],
                ]));
                scale.iter().for_each(|own| put(&mut out, (own * 16_384.0).round() as i64, 2));
            }
            if !program.is_empty() {
                out.extend(words(&[program.len() as i64]));
                out.extend(program);
            }
            return Ok(out);
        }
        let Some(contours) = glyph.get("contours") else { return Ok(Vec::new()) };
        let (mut points, mut ends): (Vec<(i64, i64, bool)>, Vec<i64>) = (Vec::new(), Vec::new());
        for contour in list(contours)? {
            for point in list(contour)? {
                let own = list(point)?;
                let at = integers(&json!(own[..2]))?;
                points.push((at[0], at[1], own.len() == 2));
            }
            ends.push(points.len() as i64 - 1);
        }
        let edge = |f: &dyn Fn(&(i64, i64, bool)) -> i64, is_low: bool| {
            let all = points.iter().map(f);
            (if is_low { all.min() } else { all.max() }).unwrap_or(0)
        };
        let usual =
            || vec![edge(&|p| p.0, true), edge(&|p| p.1, true), edge(&|p| p.0, false), edge(&|p| p.1, false)];
        let edges = head.take().unwrap_or_else(usual);
        let mut out = words(&[&[ends.len() as i64][..], &edges, &ends, &[program.len() as i64]].concat());
        out.extend(program);
        let more = glyph["flags"].as_i64().unwrap_or(0);
        for (k, point) in points.iter().enumerate() {
            put(&mut out, i64::from(point.2) | if k == 0 { more } else { 0 }, 1);
        }
        let mut last = 0;
        for x in points.iter().map(|point| point.0) {
            out.extend(words(&[x - last]));
            last = x;
        }
        last = 0;
        for y in points.iter().map(|point| point.1) {
            out.extend(words(&[y - last]));
            last = y;
        }
        Ok(out)
    }
}

/// `fvar` with `[tag, least, usual, most]` for each axis, and its flags behind if it has any, and the values of named instances, each `[name, [value, …]]` or with the number of a PostScript name behind.
fn fvar(axes: &Value, instances: Option<&Value>) -> Result<Vec<u8>> {
    let axes = list(axes)?;
    let instances = instances.map(list).transpose()?.cloned().unwrap_or_default();
    let has_names = instances.iter().any(|own| own.as_array().is_some_and(|row| row.len() > 2));
    let size = 4 + 4 * axes.len() as i64 + if has_names { 2 } else { 0 };
    let mut out = words(&[1, 0, 16, 2, axes.len() as i64, 20, instances.len() as i64, size]);
    for axis in axes {
        let [Value::String(tag), rest @ ..] = &list(axis)?[..] else { bail!("{axis} is no axis") };
        out.extend(format!("{tag:<4}").bytes().take(4));
        numbers(&json!(rest[..3]))?.iter().for_each(|own| put(&mut out, (own * 65_536.0).round() as i64, 4));
        out.extend(words(&[rest.get(3).and_then(Value::as_i64).unwrap_or(0), 256]));
    }
    for instance in &instances {
        let row = list(instance)?;
        out.extend(words(&[row[0].as_i64().context("a name has a number")?, 0]));
        numbers(&row[1])?.iter().for_each(|own| put(&mut out, (own * 65_536.0).round() as i64, 4));
        if has_names {
            out.extend(words(&[row.get(2).and_then(Value::as_i64).unwrap_or(0xFFFF)]));
        }
    }
    Ok(out)
}

/// The data of a glyph in `gvar`: a header for each region with its place in it, and the numbers of its points, if it names some, before their deltas.
fn tuples(regions: &[Value], axes: usize) -> Result<Vec<u8>> {
    let (mut heads, mut data) = (Vec::new(), Vec::new());
    for region in regions {
        let mut own = Vec::new();
        let points = region.get("points").map(integers).transpose()?;
        let mut flags = 0x8000 | region["flags"].as_i64().unwrap_or(0);
        if let Some(points) = &points {
            flags |= 0x2000;
            own.extend([points.len() as u8, 0x80 | (points.len() as u8).saturating_sub(1)]);
            let mut last = 0;
            for point in points {
                own.extend(words(&[point - last]));
                last = *point;
            }
        }
        for name in ["x", "y"] {
            for run in integers(&region[name])?.chunks(64) {
                own.push(0x40 | (run.len() as u8 - 1));
                own.extend(words(run));
            }
        }
        let tuple = |name: &str| -> Result<Vec<u8>> {
            let mut out = Vec::new();
            let all = numbers(&region[name])?;
            ensure!(all.len() == axes, "{region} has not one number for each axis");
            all.iter().for_each(|x| put(&mut out, (x * 16_384.0).round() as i64, 2));
            Ok(out)
        };
        let is_between = region.get("start").is_some();
        flags |= if is_between { 0x4000 } else { 0 };
        heads.extend(words(&[own.len() as i64, flags]));
        for name in if is_between { &["peak", "start", "end"][..] } else { &["peak"] } {
            heads.extend(tuple(name)?);
        }
        data.extend(own);
    }
    let count = regions.len() as i64 | regions.first().and_then(|own| own["count"].as_i64()).unwrap_or(0);
    Ok([words(&[count, 4 + heads.len() as i64]), heads, data].concat())
}

/// How many glyphs a font has: three, or as many as `CFF2` or the font itself says. The first one is for missing characters, and then come `A`, `B` and so on.
fn glyph_count(font: &Value) -> usize {
    let of = |all: &Value| all.as_array().map(Vec::len);
    let own = font["glyphs"].as_u64().map(|n| n as usize);
    own.or_else(|| of(&font["glyphs"])).or_else(|| of(&font["CFF2"]["glyphs"])).unwrap_or(3)
}

/// A size with its glyphs, and where the image of each begins and ends.
type Strike = (i64, Vec<(i64, usize, usize)>);

/// `EBDT`, or `EBLC` for it: a strike for each size, whose every glyph has a subtable of its own, and its metrics in front of its image, whose rows begin at a byte each.
fn bitmaps(own: &Map<String, Value>, is_place: bool) -> Result<Vec<u8>> {
    let (mut images, mut flags) = (words(&[2, 0]), Vec::new());
    let mut sizes: Vec<Strike> = Vec::new();
    for (ppem, glyphs) in own {
        let mut all = Vec::new();
        let glyphs = glyphs.as_object().context("glyphs by their numbers")?;
        flags.push((whole(ppem)?, glyphs.get("flags").and_then(Value::as_i64).unwrap_or(1)));
        for (glyph, image) in glyphs.iter().filter(|(name, _)| *name != "flags") {
            let row = list(image)?;
            let own = integers(&json!(row[..5]))?;
            let start = images.len();
            [own[1], own[0], own[2], own[3], own[4]].iter().for_each(|x| put(&mut images, *x, 1));
            images.extend(bytes_of(row.get(5).and_then(Value::as_str).unwrap_or_default())?);
            all.push((whole(glyph)?, start, images.len()));
        }
        all.sort_unstable();
        sizes.push((whole(ppem)?, all));
    }
    if !is_place {
        return Ok(images);
    }
    sizes.sort_unstable();
    let mut out = words(&[2, 0]);
    u32s(&mut out, &[sizes.len() as i64]);
    let mut lists = Vec::new();
    let start = 8 + 48 * sizes.len();
    for (ppem, all) in &sizes {
        let (mut list, mut data) = (Vec::new(), Vec::new());
        for (glyph, first, end) in all {
            list.extend(words(&[*glyph, *glyph]));
            u32s(&mut list, &[(8 * all.len() + data.len()) as i64]);
            data.extend(words(&[1, 1]));
            u32s(&mut data, &[*first as i64, 0, (end - first) as i64]);
        }
        u32s(
            &mut out,
            &[(start + lists.len()) as i64, (list.len() + data.len()) as i64, all.len() as i64, 0],
        );
        out.extend([0; 24]);
        out.extend(words(&[all.first().map_or(0, |own| own.0), all.last().map_or(0, |own| own.0)]));
        let flags = flags.iter().find(|own| own.0 == *ppem).map_or(1, |own| own.1);
        [*ppem, *ppem, 1, flags].iter().for_each(|x| put(&mut out, *x, 1));
        lists.extend([list, data].concat());
    }
    Ok([out, lists].concat())
}

/// A subtable of `cmap` with a glyph for each character.
fn mapping(format: i64, own: &Map<String, Value>, halves_too: &[i64]) -> Result<Vec<u8>> {
    let mut all: Vec<(i64, i64)> = own
        .iter()
        .map(|(c, glyph)| Ok((whole(c)?, glyph.as_i64().context("a glyph is a number")?)))
        .collect::<Result<_>>()?;
    all.sort_unstable();
    let column = |f: &dyn Fn(&(i64, i64)) -> i64| all.iter().map(f).collect::<Vec<_>>();
    Ok(match format {
        0 => {
            let mut glyphs = vec![0; 256];
            all.iter().for_each(|&(c, glyph)| glyphs[c as usize] = glyph as u8);
            [words(&[0, 262, 0]), glyphs].concat()
        }
        4 => {
            let n = all.len() as i64 + 1;
            let power = 1_i64 << (63 - n.leading_zeros());
            words(
                &[
                    &[4, 16 + 8 * n, 0, 2 * n, 2 * power, i64::from(power.trailing_zeros()), 2 * (n - power)]
                        [..],
                    &column(&|own| own.0),
                    &[0xFFFF, 0],
                    &column(&|own| own.0),
                    &[0xFFFF],
                    &column(&|own| own.1 - own.0),
                    &[1],
                    &vec![0; n as usize],
                ]
                .concat(),
            )
        }
        6 => {
            let (first, last) = (all.first().map_or(0, |own| own.0), all.last().map_or(-1, |own| own.0));
            let glyph = |c: i64| all.iter().find(|own| own.0 == c).map_or(0, |own| own.1);
            let glyphs: Vec<i64> = (first..=last).map(glyph).collect();
            words(&[&[6, 10 + 2 * glyphs.len() as i64, 0, first, glyphs.len() as i64][..], &glyphs].concat())
        }
        8 | 12 | 13 => {
            let mut out = words(&[format, 0]);
            let bits = if format == 8 { 8192 } else { 0 };
            u32s(&mut out, &[16 + bits + 12 * all.len() as i64, 0]);
            let mut halves = vec![0_u8; bits as usize];
            let first = all.iter().filter(|own| own.0 > 0xFFFF).map(|own| own.0 >> 16);
            for half in first.chain(halves_too.iter().copied()).filter(|_| format == 8) {
                halves[half as usize / 8] |= 0x80 >> (half % 8);
            }
            out.extend(halves);
            u32s(&mut out, &[all.len() as i64]);
            all.iter().for_each(|&(c, glyph)| u32s(&mut out, &[c, c, glyph]));
            out
        }
        _ => bail!("nobody writes a mapping with the format {format}"),
    })
}

fn hexadecimal(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// How far a number may be from the one that an example has: half of its last digit, and nothing for a whole one.
fn most(expected: &serde_json::Number) -> f64 {
    let digits = expected.to_string().split_once('.').map_or(0, |(_, digits)| digits.len() as i32);
    if expected.is_f64() && digits > 0 { 0.5 * 10_f64.powi(-digits) + 1e-9 } else { 1e-9 }
}

/// What an answer has otherwise than an example says, if it does: only the fields are compared that the example has. A fraction of our program is a list of two numbers.
fn differs(expected: &Value, answer: &Value, at: &str) -> Option<String> {
    let is_fraction =
        |own: &Value| own.as_array().is_some_and(|two| two.len() == 2 && two.iter().all(Value::is_number));
    match (expected, answer) {
        (Value::Object(own), _) => own.iter().find_map(|(name, own)| match answer.get(name) {
            Some(answer) => differs(own, answer, &format!("{at}{name}.")),
            None => Some(format!("no `{at}{name}` in {answer}")),
        }),
        (Value::Number(number), _) => {
            let of = |own: &Value| own.as_f64();
            let given = if is_fraction(answer) {
                of(&answer[0]).zip(of(&answer[1])).map(|(a, b)| a / b)
            } else {
                of(answer)
            };
            let is_near = given.zip(number.as_f64()).is_some_and(|(a, b)| (a - b).abs() <= most(number));
            (!is_near).then(|| format!("`{at}` is {answer} and not {expected}"))
        }
        (Value::Array(own), Value::Array(all)) if own.len() == all.len() => own
            .iter()
            .zip(all)
            .enumerate()
            .find_map(|(k, (own, answer))| differs(own, answer, &format!("{at}{k}."))),
        _ => (expected != answer).then(|| format!("`{at}` is {answer} and not {expected}")),
    }
}

/// The cases of the file, each with its font in hexadecimal digits.
pub fn cases(spec_data: &Path, version: &str) -> Result<Vec<Case>> {
    let mut all = examples::cases(spec_data)?;
    if all.is_empty() {
        return Ok(all);
    }
    let text = Text::read(&spec_data.join("opentype").join(version))?;
    for case in &mut all {
        case.request = text.asked(&case.request).with_context(|| case.id.clone())?;
        if let Some(rule) = case.request.get("rule").cloned() {
            case.expected["rule"] = rule;
            case.request = json!({"rules": "all", "font": case.request["font"]});
        }
    }
    Ok(all)
}

pub fn judge(case: &Case, answer: &Value) -> Verdict {
    // of a text an example can have the numbers of its glyphs alone, or their places or advances
    let mut answer = answer.clone();
    if let Some(all) = answer["glyphs"].as_array().filter(|all| all.iter().any(Value::is_array)).cloned() {
        for (name, k) in [("ids", 0), ("clusters", 2), ("places", 3), ("heights", 4), ("advances", 5)] {
            answer[name] = all.iter().map(|own| own[k].clone()).collect();
        }
    }
    let answer = &answer;
    let why = if let Some(rule) = case.expected.get("rule") {
        let has = |list: &str| answer[list].as_array().is_some_and(|all| all.contains(rule));
        let unread = answer["unreadable"].as_array().and_then(|all| all.iter().find(|own| own[0] == *rule));
        let kept = !has("must") && !has("should");
        match unread {
            Some(own) => Some(format!("the rule cannot be asked: {own}")),
            None if !answer["must"].is_array() => Some(format!("no rules: {answer}")),
            None => (json!(kept) != case.expected["kept"])
                .then(|| format!("kept is {kept} and not {}", case.expected["kept"])),
        }
    } else if case.expected.get("error").is_some() {
        (answer.get("fault").is_none() && answer.get("error").is_none())
            .then(|| format!("{answer} instead of an error"))
    } else {
        differs(&case.expected, answer, "")
    };
    why.map_or_else(Verdict::pass, Verdict::fail)
}

/// `fonts-check written <folder of the text>`: the requests of the input, one in a line, each with its font in hexadecimal digits, as our program takes them. So somebody can look at a font that an example writes down.
pub fn main(arguments: &[String]) -> ExitCode {
    let run = || -> Result<()> {
        let [folder] = arguments else { bail!("the folder of the text") };
        let text = Text::read(Path::new(folder))?;
        for line in std::io::stdin().lines() {
            let mut request: Value = serde_json::from_str(&line?)?;
            request = text.asked(&request)?;
            println!("{request}");
        }
        Ok(())
    };
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text() -> Text {
        let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec-data/opentype");
        let version = std::fs::read_dir(&folder).unwrap().next().unwrap().unwrap().path();
        Text::read(&version).unwrap()
    }

    /// The table of a font with a tag.
    fn table(font: &[u8], tag: &str) -> Vec<u8> {
        let long = |at: usize| u32::from_be_bytes(font[at..at + 4].try_into().unwrap()) as usize;
        let own = (0..usize::from(font[5]))
            .map(|k| 12 + 16 * k)
            .find(|at| font[*at..at + 4] == *tag.as_bytes())
            .unwrap();
        font[long(own + 8)..long(own + 8) + long(own + 12)].to_vec()
    }

    /// spec 006 FR17, spec 064 FR1: programs of TrueType and charstrings are written as the pages write them.
    #[test]
    fn programs_have_the_codes_of_the_pages() {
        let text = text();
        assert_eq!(
            text.program("SVTCA[0] PUSHB 1 7 MDAP[1] NPUSHW -2 MIRP[00110]").unwrap(),
            [0x00, 0xB1, 1, 7, 0x2F, 0x41, 1, 0xFF, 0xFE, 0xE6]
        );
        assert!(text.program("SVTCA[0] PUSHB MDAP[1]").is_err() && text.program("NOTHING").is_err());
        assert_eq!(
            text.operators("100 -200 rmoveto hintmask #60 0.5", &text.charstring, false).unwrap(),
            [239, 28, 0xFF, 0x38, 21, 19, 0x60, 255, 0, 0, 0x80, 0]
        );
        assert_eq!(
            text.operators("-2.25 BlueScale", &text.private, true).unwrap(),
            [30, 0xE2, 0xA2, 0x5F, 12, 9]
        );
    }

    /// spec 006 FR17, spec 064 FR1: a table has the fields that an example names, the counts of its arrays, and behind it what its offsets lead to.
    #[test]
    fn tables_have_the_fields_of_the_pages() {
        let text = text();
        let font = |own: Value| text.font(&own);
        let own = font(
            json!({"OS/2": {"panose": [5, 1], "usWeightClass": 700}, "head": {"macStyle": 1}, "post": null}),
        )
        .unwrap();
        let os2 = table(&own, "OS/2");
        assert_eq!((os2.len(), &os2[4..6], &os2[32..35]), (96, &[2, 188][..], &[5, 1, 0][..]));
        assert_eq!(table(&own, "head")[44..46], [0, 1]);
        assert!(
            font(json!({"OS/2": {"usWeight": 700}})).is_err()
                && font(json!({"gasp": {"is": "Nothing"}})).is_err()
        );
        let gasp = font(
            json!({"gasp": {"version": 1, "gaspRanges": [{"rangeMaxPPEM": 65535, "rangeGaspBehavior": 2}]}}),
        );
        assert_eq!(table(&gasp.unwrap(), "gasp"), words(&[1, 1, -1, 2]));
        let gsub = font(json!({"GSUB": [["liga", "ligature", [[[1, 2], 3]]]]})).unwrap();
        let ligature = words(&[1, 8, 1, 14, 1, 1, 1, 1, 4, 3, 2, 2]);
        assert!(table(&gsub, "GSUB").ends_with(&ligature));
        let cmap =
            font(json!({"glyphs": [{}, {"character": "AB"}], "cmap": [[3, 1, 6, {"65": 1, "67": 2}]]}))
                .unwrap();
        assert_eq!(table(&cmap, "cmap"), words(&[0, 1, 3, 1, 0, 12, 6, 16, 0, 65, 3, 1, 0, 2]));
    }

    /// spec 064 FR24: the font that other parts show in their pages, `tests/letters/font.txt`, is the one that `letters.json` writes down, in hexadecimal digits: `V`, `A`, `T`, `o`, `f`, `i`, `x`, `H`, `0`, a space and U+6C34, with a
    /// ligature of `f` and `i` and pairs that are kerned.
    #[test]
    fn the_font_of_letters_is_what_is_written_down() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/letters/font.txt");
        let font = text().font(&serde_json::from_str(include_str!("letters.json")).unwrap()).unwrap();
        let there: String = std::fs::read_to_string(path).unwrap().split_whitespace().collect();
        assert_eq!(hexadecimal(&font), there);
    }

    /// spec 006 FR17: an example says some fields of an answer, and a number with a point is right up to half of its last digit.
    #[test]
    fn answers_are_held_to_what_an_example_says() {
        let is = |expected: Value, answer: Value| differs(&expected, &answer, "").is_none();
        assert!(
            is(json!({"a": 4.83}), json!({"a": [4834, 1000], "b": 1}))
                && !is(json!({"a": 4.83}), json!({"a": [4836, 1000]}))
        );
        assert!(
            is(json!({"a": [1, 2]}), json!({"a": [[2, 2], 2]}))
                && !is(json!({"a": [1]}), json!({"a": [1, 2]}))
        );
        assert!(!is(json!({"a": null}), json!({})) && is(json!({"a": null}), json!({"a": null})));
        let case = |expected: Value| Case { id: String::new(), request: json!({}), expected };
        let of = |expected: Value, answer: Value| {
            judge(&case(expected), &answer).status == conformance::Status::Pass
        };
        let broken = json!({"must": ["a#b/1"], "should": [], "unreadable": [["a#b/2", "why"]]});
        assert!(
            of(json!({"rule": "a#b/1", "kept": false}), broken.clone())
                && of(json!({"rule": "a#b/3", "kept": true}), broken.clone())
        );
        assert!(
            !of(json!({"rule": "a#b/1", "kept": true}), broken.clone())
                && !of(json!({"rule": "a#b/2", "kept": true}), broken)
        );
        let glyphs =
            json!({"glyphs": [[7, "", 0, [1, 2], [0, 1], [500, 1]], [3, "", 1, [5, 1], [0, 1], [90, 1]]]});
        assert!(of(json!({"ids": [7, 3], "advances": [500, 90], "places": [0.5, 5]}), glyphs));
    }
}
