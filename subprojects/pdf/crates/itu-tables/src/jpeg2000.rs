//! JPEG 2000: the tables of ITU-T T.800 that its decoder looks things up in: the markers (table A.2), what the parameters of marker segments and boxes can be
//! (annexes A and I), the contexts of the coefficients' bits (annex D), the words for the number of coding passes (table B.4), the 9-7 filter (annex F), the
//! irreversible transform of components (annex G) and the types of boxes (table I.2).
//!
//! Of T.801 it is what a reader of its baseline needs beside that: all markers that it adds (table A.19), what the parameters of the segments for arrays and curves can
//! be (A.3.6 to A.3.10), the boxes that say what an image is (table M.13) and the illuminants of CIELab (table M.29).
//!
//! The arithmetic coder is that of T.88, and both texts have to print the same estimates. The parameters of the 9-7 filter are made from their closed forms too,
//! and have to be the numbers that are printed.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::tables::{Cell, Table};
use units::marks::number_of;

/// The first rows by which the tables are found, as numbers of their words, for these may not stand here (spec 003 FR14).
mod titles {
    pub const MARKERS: u64 = 0x6f7f_1db9_9f28_01d9;
    /// What a marker segment has, as two kinds of tables; and what a box has.
    pub const PARAMETERS: [u64; 3] = [0x32f0_8c55_a0b8_337a, 0x6293_3e57_4bb2_bded, 0x4cd6_85e0_7943_7db7];
    pub const OFFSETS: u64 = 0xa58c_cee4_17c9_0082;
    pub const PASSES: u64 = 0x9c07_e425_3eb6_9cb1;
    pub const ESTIMATES: u64 = 0x852e_d66d_ec2d_e0a6;
    pub const SIGNIFICANCE: u64 = 0xa265_15a9_bfe8_445a;
    pub const CONTRIBUTIONS: u64 = 0xc757_aec5_2d59_7d49;
    pub const SIGNS: u64 = 0xe4d1_99da_796b_7fea;
    pub const REFINEMENT: u64 = 0x3840_9b60_3b45_2174;
    pub const FIRST: u64 = 0xf915_e8d0_0149_bdd4;
    pub const GAINS: u64 = 0x9855_703e_c2ea_59c3;
    pub const LEFT: u64 = 0x91bd_787e_cb21_8989;
    pub const RIGHT: u64 = 0xb34b_051f_0319_b16b;
    pub const LIFTING: u64 = 0xdd30_4d43_a4e3_1eb0;
    pub const FILTER: u64 = 0xaeea_6126_ccc5_1647;
    pub const BOXES: u64 = 0xc6c0_5ff9_faa6_5def;
    /// Those of T.801: the markers and the boxes that it adds, and the illuminants of a space.
    pub const MORE_MARKERS: u64 = 0x1e38_9cf5_26c9_dd2f;
    pub const MORE_BOXES: u64 = 0x1135_b4ba_1ba4_7ccf;
    pub const ILLUMINANTS: u64 = 0x9464_9796_398e_3ccb;
}

/// The marker segments of T.801 that a reader of its baseline needs (M.9.2.3), whose parameters are read: the others say what it passes over.
const NEEDED: [&str; 5] = ["CBD", "MCT", "MCC", "MCO", "NLT"];

/// Parameters whose values are no ranges, but stand in tables of their own, depend on others or are nothing but bytes.
const OTHERS: usize = 46;

/// The box whose number is another one than its four letters are, in the table; its own section has the right one (docs/spec-issues/).
const SLIPS: [(&str, u32); 1] = [("ulst", 0x7563_7374)];

/// Two boxes of T.801 whose numbers spell `xmld` and `xmlh`, in the table and in their own sections (docs/spec-issues/). No reader of images needs them.
const SLIPS_OF_T801: [(&str, u32); 2] = [("dxml", 0x786d_6c64), ("hxml", 0x786d_6c68)];

/// The boxes of T.801 that say what an image is, for a reader of its baseline (M.9.2): all others it passes over (M.12).
const NEEDED_BOXES: [&str; 9] = ["jpch", "jplh", "cgrp", "opct", "creg", "ftbl", "flst", "cref", "mdat"];

fn plain(text: &str) -> String {
    text.replace(['–', '−'], "-")
}

/// A symbol without what stands above or below it: `Ssiz^i`, `required^a`.
fn bare(text: &str) -> &str {
    text.split(['^', '_', '{']).next().unwrap_or_default().trim()
}

fn text(table: &Table, row: usize, column: usize) -> Result<String> {
    let cell = table.row(row).find(|cell| cell.column == column);
    Ok(cell.with_context(|| format!("no cell in row {row}, column {column}"))?.text().trim().to_string())
}

/// All tables with this first row, in their order.
fn all(tables: &[Table], title: u64) -> Vec<&Table> {
    let of = |table: &Table| number_of(&table.row(0).map(Cell::text).collect::<Vec<_>>().join("\n"));
    tables.iter().filter(|table| of(table) == title).collect()
}

fn one(tables: &[Table], title: u64) -> Result<&Table> {
    let found = all(tables, title);
    ensure!(found.len() == 1, "{} tables have the first row {title:#018x}", found.len());
    Ok(found[0])
}

/// A number whose digits stand in groups, or a power of two less one: `65 534`, `(2^{32} - 1)`.
fn natural(text: &str) -> Option<u128> {
    let text: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    if let Some(power) = text.strip_prefix("(2^{") {
        let (power, less) = power.strip_suffix(')')?.split_once("}-")?;
        return Some((1u128.checked_shl(power.parse().ok()?)?).wrapping_sub(less.parse().ok()?));
    }
    text.parse().ok().filter(|own: &u128| own.to_string() == text)
}

/// What a parameter can be: `10`, `0 to 254`, `4-65534`, `0, or 14 to (2^{32} - 1)`.
fn ranges(text: &str) -> Option<Vec<(u128, u128)>> {
    let text = plain(text).replace('\n', " ");
    if let Some((least, most)) = text.split_once('-').filter(|(least, _)| least.parse::<u128>().is_ok()) {
        return Some(vec![(natural(least)?, natural(most)?)]);
    }
    let of = |part: &str| match part.split_once(" to ") {
        Some((least, most)) => Some((natural(least)?, natural(most)?)),
        None => natural(part).map(|own| (own, own)),
    };
    text.split(", ").map(|part| of(part.strip_prefix("or ").unwrap_or(part))).collect()
}

/// A parameter by its name, and the ranges of its values.
type Parameter = (String, Vec<(u128, u128)>);

/// The parameters that are ranges, by their names, each once.
fn parameters(tables: &[Table]) -> Result<Vec<Parameter>> {
    let mut found: Vec<Parameter> = Vec::new();
    let mut others = 0;
    for table in titles::PARAMETERS.iter().flat_map(|title| all(tables, *title)) {
        for row in 1..table.rows {
            let (name, value) = (text(table, row, 0)?, text(table, row, 2)?);
            // The marker itself.
            if value.starts_with("0xFF") {
                continue;
            }
            // Where there are many components, their numbers have two bytes. That a sub-parameter goes to the largest one behind another is said by its section.
            let value = value.split("; if Csiz < 257").next().unwrap_or_default().to_string();
            let Some(own) = ranges(&value) else {
                others += 1;
                continue;
            };
            let name = bare(&name).to_string();
            match found.iter().find(|(other, _)| *other == name) {
                None => found.push((name, own)),
                Some((_, before)) => ensure!(*before == own, "{name} is {before:?} and {own:?}"),
            }
        }
    }
    ensure!(others == OTHERS, "{others} parameters are no ranges, and not {OTHERS}");
    Ok(found)
}

/// Whether a header has to have a marker, by the words of its cell.
fn need(text: &str) -> Result<&'static str> {
    Ok(match bare(&text.replace('\n', " ")) {
        "required" | "last marker" => ".required",
        "optional" => ".optional",
        own if own.starts_with("not allowed") || own.starts_with("optional inside") => ".notAllowed",
        own => bail!("`{own}` says nothing of a header"),
    })
}

fn markers(table: &Table) -> Result<Vec<(String, u32, &'static str, &'static str)>> {
    let mut found = Vec::new();
    for row in 1..table.rows - 1 {
        // A row with a title for those below it.
        if text(table, row, 1)?.is_empty() {
            continue;
        }
        let code = text(table, row, 2)?;
        let own = u32::from_str_radix(code.strip_prefix("0x").context("no hexadecimal number")?, 16)?;
        ensure!(format!("0x{own:04X}") == code, "`{code}` is read as {own:X}");
        found.push((text(table, row, 1)?, own, need(&text(table, row, 3)?)?, need(&text(table, row, 4)?)?));
    }
    Ok(found)
}

/// What a sum of neighbors has to be: the number itself, at least it, or anything.
fn condition(text: &str) -> Result<(u32, u32)> {
    const MOST: u32 = 9;
    let text = bare(text);
    Ok(match (text, text.strip_prefix('≥')) {
        ("x", _) => (0, MOST),
        (_, Some(least)) => (least.parse()?, MOST),
        _ => (text.parse()?, text.parse()?),
    })
}

fn integer(text: &str) -> Result<i64> {
    plain(text).parse().with_context(|| format!("`{text}` is no number"))
}

/// Table D.1, which goes over two pages: the label, and for each of the three kinds of sub-bands what the sums have to be.
fn significance(tables: &[Table]) -> Result<String> {
    let mut lines = Vec::new();
    for (table, first) in all(tables, titles::SIGNIFICANCE).into_iter().zip([2, 1]) {
        for row in first..table.rows {
            let cells: Vec<&Cell> = table.row(row).collect();
            // The notes below it.
            if cells.len() < 9 {
                continue;
            }
            let own: Vec<(u32, u32)> =
                (0..8).map(|i| condition(&text(table, row, i)?)).collect::<Result<_>>()?;
            let label: usize = text(table, row, 8)?.parse()?;
            ensure!(label + lines.len() == 8, "the label {label} is the line {}", lines.len());
            lines.push(format!(
                "({label}, ({:?}, {:?}, {:?}), ({:?}, {:?}, {:?}), ({:?}, {:?}))",
                own[0], own[1], own[2], own[3], own[4], own[5], own[6], own[7]
            ));
        }
    }
    ensure!(lines.len() == 9, "{} labels", lines.len());
    Ok(lines.join(",\n  "))
}

/// Table D.2: the state of a neighbor, as 1, -1 or 0.
fn state(text: &str) -> Result<i64> {
    Ok(match text.split_once(", ") {
        Some((_, "positive")) => 1,
        Some((_, "negative")) => -1,
        None if text.starts_with("in") => 0,
        _ => bail!("`{text}` is no state"),
    })
}

fn signed(own: i64) -> String {
    if own < 0 { format!("({own})") } else { own.to_string() }
}

/// Table B.4: from which number of passes to which, the bits in front that say so, and how many follow.
fn passes(table: &Table) -> Result<Vec<(u32, u32, String, usize)>> {
    let mut found = Vec::new();
    let mut next = 1;
    for row in 1..table.rows {
        let (count, words) = (text(table, row, 0)?, text(table, row, 1)?);
        let (first, last) = count.split_once(" to ").unwrap_or((&count, &count));
        let (first, last): (u32, u32) = (first.parse()?, last.parse()?);
        let words: Vec<String> = words.split("to").map(|word| word.split_whitespace().collect()).collect();
        let (least, most) = (&words[0], words.last().context("no word")?);
        ensure!(first == next && least.len() == most.len(), "`{count}` does not follow");
        let same = least.bytes().zip(most.bytes()).take_while(|(a, b)| a == b).count();
        let bits = least.len() - same;
        let values = if bits == 0 { 1 } else { u32::from_str_radix(&most[same..], 2)? + 1 };
        ensure!(
            least[same..].bytes().all(|b| b == b'0') && values == last - first + 1,
            "`{count}` has {values} words"
        );
        found.push((first, last, least[..same].to_string(), bits));
        next = last + 1;
    }
    Ok(found)
}

/// A number with fifteen decimals in groups of three, as a whole number of their last place.
fn decimals(text: &str) -> Result<i64> {
    let text: String = plain(text).chars().filter(|c| !c.is_whitespace()).collect();
    let (whole, rest) = text.split_once('.').with_context(|| format!("`{text}` has no point"))?;
    ensure!(rest.len() == 15, "`{text}` has {} decimals", rest.len());
    Ok(format!("{whole}{rest}").parse()?)
}

/// Tables F.4 to F.7: the numbers that are printed, and the closed forms that they are said to be.
fn lifting(tables: &[Table]) -> Result<Vec<i64>> {
    let mut printed: Vec<Vec<i64>> = Vec::new();
    let own = all(tables, titles::LIFTING);
    ensure!(own.len() == 3, "{} tables of parameters", own.len());
    for table in [own[0], one(tables, titles::FILTER)?, own[1], own[2]] {
        printed.push((1..table.rows).map(|row| decimals(&text(table, row, 2)?)).collect::<Result<_>>()?);
    }
    let root = 15f64.sqrt();
    let a = ((63.0 - 14.0 * root) / (1080.0 * root)).cbrt();
    let b = -((63.0 + 14.0 * root) / (1080.0 * root)).cbrt();
    let x1 = a + b - 1.0 / 6.0;
    let real = -(a + b) / 2.0 - 1.0 / 6.0;
    let square = ((a + b) / 2.0 + 1.0 / 6.0).powi(2) + 3.0 * (a - b).powi(2) / 4.0;
    let g = [
        5.0 * x1 * (48.0 * square - 16.0 * real + 3.0) / 32.0,
        -5.0 * x1 * (8.0 * square - real) / 8.0,
        5.0 * x1 * (4.0 * square + 4.0 * real - 1.0) / 16.0,
        -5.0 * x1 * real / 8.0,
        5.0 * x1 / 64.0,
    ];
    let r0 = -g[0] + 2.0 * g[1] * g[4] / g[3];
    let r1 = -g[2] + g[4] + g[1] * g[4] / g[3];
    let s0 = g[1] - g[3] - g[3] * r0 / r1;
    let t0 = r0 - 2.0 * r1;
    let made = [
        vec![-g[4] / g[3], g[3] / r1, r1 / s0, s0 / t0, 1.0 / t0],
        g.to_vec(),
        vec![r0, r1, s0, t0],
        vec![a, b, x1, real, square],
    ];
    for (own, printed) in made.iter().zip(&printed) {
        ensure!(own.len() == printed.len(), "{} numbers and {}", own.len(), printed.len());
        for (own, printed) in own.iter().zip(printed) {
            ensure!((own - *printed as f64 / 1e15).abs() < 1e-13, "{own} is printed as {printed}");
        }
    }
    Ok(printed.remove(0))
}

/// How far a signal goes on, for the 5-3 and for the 9-7 filter, where its end is even and where it is odd.
fn extension(table: &Table) -> Result<[[usize; 2]; 2]> {
    let mut found = [[0; 2]; 2];
    for row in 1..table.rows {
        let at = ["even", "odd"].iter().position(|own| text(table, row, 0).is_ok_and(|text| text == *own));
        found[at.context("neither even nor odd")?] =
            [text(table, row, 1)?.parse()?, text(table, row, 2)?.parse()?];
    }
    ensure!(table.rows == 3, "{} rows", table.rows);
    Ok(found)
}

/// The factors of a line `A_0(x, y) = B_0(x, y) + 2 B_2(x, y) (G-n)`, for the three components, as digits behind their signs and a point.
fn factors(line: &str) -> Result<[String; 3]> {
    let line = plain(line);
    let sum = line.split_once('=').context("no equation")?.1;
    let sum: String = sum.split("(G-").next().unwrap_or_default().split_whitespace().collect();
    let mut found = [const { String::new() }; 3];
    let mut rest = sum.as_str();
    while let Some(at) = rest.find("(x,y)") {
        let (term, behind) = (&rest[..at], &rest[at + 5..]);
        let (factor, component) = term.split_at(term.find(['I', 'Y']).context("no component")?);
        let component: usize = component[1..].trim_start_matches('_').parse()?;
        let sign = if factor.starts_with('-') { "-" } else { "" };
        let digits = factor.trim_start_matches(['+', '-']);
        let digits = if digits.is_empty() { "1" } else { digits };
        ensure!(digits.bytes().all(|b| b.is_ascii_digit() || b == b'.'), "`{factor}` is no factor");
        found[component] = format!("{sign}{digits}");
        rest = behind;
    }
    ensure!(rest.is_empty(), "`{rest}` is left of `{line}`");
    Ok(found)
}

/// The types of boxes: four characters, which the table has as a number, too.
fn boxes(tables: &[Table]) -> Result<Vec<(String, u32)>> {
    let mut found = Vec::new();
    for (table, column) in all(tables, titles::BOXES).into_iter().zip([2, 3]) {
        for row in 1..table.rows {
            let own = text(table, row, column)?;
            let (letters, number) = own.split_once(" (0").context("a type without its number")?;
            let letters = letters.trim_matches(['\'', '‘', '’']).replace("\\040", " ");
            let number: String = number.chars().filter(char::is_ascii_hexdigit).collect();
            let printed = u32::from_str_radix(&number, 16)?;
            ensure!(letters.len() == 4, "`{letters}` is no type");
            let made = u32::from_be_bytes(letters.as_bytes().try_into()?);
            ensure!(made == printed || SLIPS.contains(&(&*letters, printed)), "`{letters}` is {printed:#x}");
            found.push((letters.trim_end().to_string(), made));
        }
    }
    Ok(found)
}

/// The markers that T.801 adds (table A.19): a name, the symbol, the code, and whether each header can have it.
fn more_markers(table: &Table) -> Result<Vec<(String, u32, &'static str, &'static str)>> {
    let mut found = Vec::new();
    for row in 1..table.rows - 1 {
        let code = text(table, row, 2)?;
        let own = u32::from_str_radix(code.strip_prefix("0x").context("no hexadecimal number")?, 16)?;
        let need = |column: usize| -> Result<&'static str> {
            Ok(match &*text(table, row, column)? {
                "optional" => ".optional",
                "no" => ".notAllowed",
                other => bail!("`{other}` says nothing of a header"),
            })
        };
        found.push((text(table, row, 1)?, own, need(3)?, need(4)?));
    }
    ensure!(found.len() == 13, "{} markers of T.801", found.len());
    Ok(found)
}

/// The parameters that are ranges in the segments of T.801 that are read. One that only the first segment of several has is said in two lines, the second of which is its
/// range.
fn more_parameters(tables: &[Table]) -> Result<Vec<Parameter>> {
    let mut found: Vec<Parameter> = Vec::new();
    let mut seen = Vec::new();
    for table in all(tables, titles::PARAMETERS[0]) {
        let marker = text(table, 1, 0)?;
        if !NEEDED.contains(&&*marker) {
            continue;
        }
        for row in 2..table.rows {
            let (name, value) = (text(table, row, 0)?, text(table, row, 2)?);
            let Some(own) = ranges(value.lines().last().unwrap_or_default()) else { continue };
            found.push((bare(&name).to_string(), own));
        }
        seen.push(marker);
    }
    ensure!(seen == ["CBD", "MCT", "MCC", "MCO", "NLT"], "the segments {seen:?} of T.801 have tables");
    Ok(found)
}

/// The boxes that T.801 adds and that are read (table M.13), which has some of T.800, too. In one place a number has no space.
fn more_boxes(tables: &[&Table], known: &[(String, u32)]) -> Result<Vec<(String, u32)>> {
    let mut found: Vec<(String, u32)> = Vec::new();
    for table in tables {
        for row in 1..table.rows {
            let own = text(table, row, 1)?.replace('\n', " ");
            let (letters, number) = own.split_once(" (0").context("a type without its number")?;
            let letters = letters.trim_matches(['\'', '‘', '’']).replace("\\040", " ");
            let number: String = number.chars().filter(char::is_ascii_hexdigit).collect();
            let printed = u32::from_str_radix(&number, 16)?;
            if known.iter().any(|(_, code)| *code == printed) {
                continue;
            }
            ensure!(letters.len() == 4, "`{letters}` is no type");
            let made = u32::from_be_bytes(letters.as_bytes().try_into()?);
            ensure!(
                made == printed || SLIPS_OF_T801.contains(&(&*letters, printed)),
                "`{letters}` is {printed:#x}"
            );
            if NEEDED_BOXES.contains(&&*letters) {
                found.push((letters.trim_end().to_string(), made));
            }
        }
    }
    ensure!(found.len() == NEEDED_BOXES.len(), "{} boxes of T.801", found.len());
    Ok(found)
}

/// The illuminants of CIELab by their names, and the four bytes that stand for each (T.801, table M.29).
fn illuminants(table: &Table) -> Result<Vec<String>> {
    (1..table.rows)
        .map(|row| {
            let name = text(table, row, 0)?;
            let name = name.split_whitespace().last().context("an illuminant without a name")?;
            let number: String = text(table, row, 1)?.split_whitespace().collect();
            let own = u32::from_str_radix(number.strip_prefix("0x").context("no hexadecimal number")?, 16)?;
            let bytes: Vec<u8> = own.to_be_bytes().into_iter().filter(|byte| *byte != 0).collect();
            ensure!(name.as_bytes() == bytes || name.as_bytes().ends_with(&bytes), "{name} is {own:#x}");
            Ok(format!("(\"{name}\", 0x{own:08X})"))
        })
        .collect()
}

/// The rows of a list, so many in a line.
fn list(rows: &[String], in_a_line: usize) -> String {
    rows.chunks(in_a_line).map(|own| own.join(", ")).collect::<Vec<_>>().join(",\n  ")
}

/// The module: from the tables of T.800, those of T.88 and of T.801, and the lines of a section of T.800 by its name.
pub fn module(
    tables: &[Table],
    of_t88: &[Table],
    of_t801: &[Table],
    lines: impl Fn(&str) -> Result<Vec<String>>,
) -> Result<String> {
    let estimates = |tables: &[Table]| -> Result<Vec<String>> {
        let mut found = Vec::new();
        for table in all(tables, titles::ESTIMATES) {
            for row in (2..table.rows).flat_map(|row| table.by_lines(row)) {
                // In one place the text has a small letter for a 1.
                found.push(format!(
                    "{} {} {}",
                    row[1].replace('l', "1"),
                    row[2].replace(' ', ""),
                    row[4..].join(" ")
                ));
            }
        }
        ensure!(found.len() == 47, "{} estimates", found.len());
        Ok(found)
    };
    let (own, other) = (estimates(tables)?, estimates(of_t88)?);
    let differs = own.iter().zip(&other).find(|(own, other)| own != other);
    ensure!(differs.is_none(), "an estimate of T.800 is another one than that of T.88: {differs:?}");
    let markers = markers(one(tables, titles::MARKERS)?)?;
    let symbols: Vec<&str> = markers.iter().map(|(symbol, ..)| &**symbol).collect();
    let parameters = parameters(tables)?;
    let names: Vec<&str> = parameters.iter().map(|(name, _)| &**name).collect();
    let boxes = boxes(tables)?;

    let mut out = format!(
        "namespace Pdf.Jpeg2000.Gen\n\n/-- The markers by their symbols (T.800, table A.2). -/\ninductive Marker where\n  | {}\nderiving Repr, DecidableEq, Inhabited\n\n\
         /-- Whether a header has to have a marker, can have it, or can't. -/\ninductive Need where\n  | required\n  | optional\n  | notAllowed\nderiving Repr, DecidableEq, Inhabited\n\n\
         /-- The code of each marker, and whether the main header and that of a tile-part have it (T.800, table A.2). -/\ndef markers : List (Marker × Nat × Need × Need) := [\n  ",
        symbols.join(" | ")
    );
    let rows: Vec<String> = markers
        .iter()
        .map(|(symbol, code, main, tile)| format!("(.{symbol}, 0x{code:04X}, {main}, {tile})"))
        .collect();
    out += &list(&rows, 3);

    let rows: Vec<String> = names.chunks(16).map(|own| own.join(" | ")).collect();
    let _ = write!(
        out,
        "]\n\n/-- The parameters of marker segments and boxes whose values are ranges, by their names (T.800, tables A.5 to A.43 and I.1 to I.25). -/\n\
         inductive Parameter where\n  | {}\nderiving Repr, DecidableEq, Inhabited\n\n/-- The least and the largest value of each range. -/\ndef Parameter.ranges : Parameter → List (Nat × Nat)\n",
        rows.join("\n  | ")
    );
    out += &cases(&parameters);
    let offsets = one(tables, titles::OFFSETS)?;
    let gains = one(tables, titles::GAINS)?;
    let mut bands = Vec::new();
    for row in 1..offsets.rows {
        let name = text(offsets, row, 0)?;
        let name = name.split([' ', '\n']).next().unwrap_or_default();
        let name = &name[name.len() - 2..];
        let gain = (1..gains.rows).find(|row| text(gains, *row, 0).is_ok_and(|own| own.ends_with(name)));
        let gain = gain.context("a sub-band without its gain")?;
        let (whole, log): (u32, u32) = (text(gains, gain, 1)?.parse()?, text(gains, gain, 2)?.parse()?);
        ensure!(whole == 1 << log, "the gain {whole} is 2^{log}");
        bands.push(format!("(.{name}, {}, {}, {log})", text(offsets, row, 1)?, text(offsets, row, 2)?));
    }
    let _ = write!(
        out,
        "\n/-- The four kinds of sub-bands (F.3.1): how each was filtered from left to right, and then from top to bottom. -/\ninductive Kind where\n  | LL\n  | HL\n  | LH\n  | HH\nderiving Repr, DecidableEq, Inhabited\n\n\
         /-- Where the coefficients of a kind stand among those of all four (T.800, table B.1), and the exponent of their gain (table E.1). -/\ndef kinds : List (Kind × Nat × Nat × Nat) := [{}]\n",
        bands.join(", ")
    );
    let of: Vec<String> = passes(one(tables, titles::PASSES)?)?
        .iter()
        .map(|(first, last, word, bits)| format!("({first}, {last}, {}, 0b{word}, {bits})", word.len()))
        .collect();
    let _ = write!(
        out,
        "\n/-- The words for a number of coding passes: from which number on and up to which, how many bits say so, these bits, and how many follow that count on\n\
         (T.800, table B.4). -/\ndef passes : List (Nat × Nat × Nat × Nat × Nat) := [\n  {}]\n",
        list(&of, 4)
    );
    let _ = write!(
        out,
        "\n/-- The labels of the contexts for significance (T.800, table D.1): the first line that fits. Each has the least and the largest sum of the significant\n\
         neighbors to the sides, above and below, and at the corners: for LL and LH, for HL, and for HH, where the first two sums are one. -/\n\
         def significance : List (Nat × ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat))) := [\n  {}]\n",
        significance(tables)?
    );
    let table = one(tables, titles::CONTRIBUTIONS)?;
    let of = |row: usize| -> Result<String> {
        let (first, second) = (state(&text(table, row, 0)?)?, state(&text(table, row, 1)?)?);
        Ok(format!("({}, {}, {})", signed(first), signed(second), signed(integer(&text(table, row, 2)?)?)))
    };
    let rows: Vec<String> = (1..table.rows).map(of).collect::<Result<_>>()?;
    let _ = write!(
        out,
        "\n/-- What two neighbors on both sides give together, by the signs of those that are significant (T.800, table D.2). -/\ndef contributions : List (Int × Int × Int) := [\n  {}]\n",
        list(&rows, 5)
    );
    let table = one(tables, titles::SIGNS)?;
    let of = |row: usize| -> Result<String> {
        let own: Vec<String> =
            (0..4).map(|i| Ok(signed(integer(&text(table, row, i)?)?))).collect::<Result<_>>()?;
        Ok(format!("({})", own.join(", ")))
    };
    let rows: Vec<String> = (1..table.rows).map(of).collect::<Result<_>>()?;
    let _ = write!(
        out,
        "\n/-- The label of the context for a sign, and the bit that turns it round, by what the neighbors to the sides and those above and below give\n(T.800, table D.3). -/\n\
         def signs : List (Int × Int × Nat × Nat) := [\n  {}]\n",
        list(&rows, 5)
    );
    let table = one(tables, titles::REFINEMENT)?;
    let mut rows = Vec::new();
    for row in 1..table.rows - 1 {
        let (least, most) = condition(&text(table, row, 0)?)?;
        rows.push(format!("(({least}, {most}), {}, {})", text(table, row, 1)?, text(table, row, 2)?));
    }
    let _ = write!(
        out,
        "\n/-- The label of the context for a further bit: by the sum of all significant neighbors, and by whether it is the first such bit (T.800, table D.4). -/\n\
         def refinement : List ((Nat × Nat) × Bool × Nat) := [{}]\n",
        rows.join(", ")
    );
    let table = one(tables, titles::FIRST)?;
    let first: Vec<usize> =
        (1..table.rows).map(|row| Ok(text(table, row, 1)?.parse()?)).collect::<Result<_>>()?;
    ensure!(
        (1..table.rows).all(|row| text(table, row, 2).is_ok_and(|own| own == "0")) && first.len() == 4,
        "table D.7"
    );
    let _ = write!(
        out,
        "\n/-- The first estimates (T.800, table D.7), for each of which 0 is more probable: of the context for equal chances, of that for runs, of the label 0, and of\nall others. -/\n\
         def firstUniform : Nat := {}\ndef firstRun : Nat := {}\ndef firstZero : Nat := {}\ndef firstOther : Nat := {}\n",
        first[0], first[1], first[2], first[3]
    );
    let own = lifting(tables)?;
    out += "\n/-- The parameters of the 9-7 filter, as whole numbers of 10^-15 (T.800, table F.4). -/\n";
    for (name, value) in ["alpha", "beta", "gamma", "delta", "K"].iter().zip(&own) {
        let _ = writeln!(out, "def {name} : Int := {value}");
    }
    let (left, right) = (all(tables, titles::LEFT), all(tables, titles::RIGHT));
    ensure!(
        left.len() == 2 && right.len() == 2,
        "the extensions are {} and {} tables",
        left.len(),
        right.len()
    );
    let of = |table: &Table| -> Result<String> {
        let [even, odd] = extension(table)?;
        Ok(format!("(({}, {}), ({}, {}))", even[0], even[1], odd[0], odd[1]))
    };
    let _ = write!(
        out,
        "\n/-- By how many values at least a signal goes on, to the left and to the right, with an even end and with an odd one, for the 5-3 and for the 9-7 filter:\n\
         for the inverse transform (T.800, tables F.2, F.3) and for the other one (tables F.8, F.9). -/\n\
         def inverseExtension : ((Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat)) := ({}, {})\n\
         def forwardExtension : ((Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat)) := ({}, {})\n",
        of(left[0])?,
        of(right[0])?,
        of(left[1])?,
        of(right[1])?
    );
    let equations = |section: &str| -> Result<Vec<String>> {
        let own = lines(section)?.into_iter().filter(|line| line.contains("(G-") && line.contains('='));
        own.map(|line| {
            Ok(format!(
                "({})",
                factors(&line)?.map(|own| if own.is_empty() { "0".into() } else { own }).join(", ")
            ))
        })
        .collect()
    };
    let (forward, inverse) = (equations("G.3.1")?, equations("G.3.2")?);
    ensure!(forward.len() == 3 && inverse.len() == 3, "{} and {} equations", forward.len(), inverse.len());
    let _ = write!(
        out,
        "\n/-- The irreversible transform of three components, a row for each that comes out (T.800, equations G-9 to G-11), and its inverse (G-12 to G-14). -/\n\
         def forwardComponents : List (Rat × Rat × Rat) := [{}]\ndef inverseComponents : List (Rat × Rat × Rat) := [{}]\n",
        forward.join(", "),
        inverse.join(", ")
    );
    let types: Vec<&str> = boxes.iter().map(|(letters, _)| &**letters).collect();
    let rows: Vec<String> =
        boxes.iter().map(|(letters, code)| format!("(.{letters}, 0x{code:08X})")).collect();
    let _ = write!(
        out,
        "\n/-- The boxes by their types (T.800, table I.2). -/\ninductive Box where\n  | {}\nderiving Repr, DecidableEq, Inhabited\n\n/-- The four characters of each type as a number. -/\n\
         def boxes : List (Box × Nat) := [\n  {}]\n\n{}end Pdf.Jpeg2000.Gen\n",
        types.join(" | "),
        list(&rows, 6),
        extended(of_t801, &boxes)?
    );
    Ok(out)
}

/// What T.801 adds, from its tables: each in a type of its own, so that nobody takes it for something of T.800.
fn extended(tables: &[Table], boxes: &[(String, u32)]) -> Result<String> {
    let markers = more_markers(one(tables, titles::MORE_MARKERS)?)?;
    let parameters = more_parameters(tables)?;
    let boxes = more_boxes(&all(tables, titles::MORE_BOXES), boxes)?;
    let symbols: Vec<&str> = markers.iter().map(|(symbol, ..)| &**symbol).collect();
    let codes: Vec<String> = markers
        .iter()
        .map(|(symbol, code, main, tile)| format!("(.{symbol}, 0x{code:04X}, {main}, {tile})"))
        .collect();
    let names: Vec<&str> = parameters.iter().map(|(name, _)| &**name).collect();
    let types: Vec<&str> = boxes.iter().map(|(letters, _)| &**letters).collect();
    let numbers: Vec<String> =
        boxes.iter().map(|(letters, code)| format!("(.{letters}, 0x{code:08X})")).collect();
    let mut out = String::new();
    let _ = write!(
        out,
        "/-! ## What T.801 adds -/\n\n/-- The markers that it adds, by their symbols (T.801, table A.19). -/\ninductive Extension where\n  | {}\nderiving Repr, DecidableEq, Inhabited\n\n\
         /-- The code of each, and whether the main header and that of a tile-part can have it (T.801, table A.19). -/\n\
         def extensions : List (Extension × Nat × Need × Need) := [\n  {}]\n\n\
         /-- The parameters of its marker segments for arrays and curves whose values are ranges, by their names (T.801, tables A.29 to A.41). -/\n\
         inductive MoreParameter where\n  | {}\nderiving Repr, DecidableEq, Inhabited\n\n/-- The least and the largest value of each range. -/\ndef MoreParameter.ranges : MoreParameter → List (Nat × Nat)\n{}\n\
         /-- The boxes that it adds and that say what an image is, by their types (T.801, table M.13). -/\ninductive MoreBox where\n  | {}\nderiving Repr, DecidableEq, Inhabited\n\n\
         /-- The four characters of each type as a number. -/\ndef moreBoxes : List (MoreBox × Nat) := [\n  {}]\n\n\
         /-- The illuminants that a color in CIELab can be measured under, and the four bytes that stand for each (T.801, table M.29). -/\n\
         def illuminants : List (String × Nat) := [\n  {}]\n\n",
        symbols.join(" | "),
        list(&codes, 3),
        names.join(" | "),
        cases(&parameters),
        types.join(" | "),
        list(&numbers, 6),
        list(&illuminants(one(tables, titles::ILLUMINANTS)?)?, 6)
    );
    Ok(out)
}

/// The ranges of some parameters, a line for each.
fn cases(all: &[Parameter]) -> String {
    let of = |(name, own): &Parameter| {
        let own: Vec<String> = own.iter().map(|(least, most)| format!("({least}, {most})")).collect();
        format!("  | .{name} => [{}]\n", own.join(", "))
    };
    all.iter().map(of).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fax::tests::table;

    /// A table of single lines, a row for each.
    fn rows(columns: usize, own: &[&[&str]]) -> Table {
        let lines: Vec<Vec<[&str; 1]>> =
            own.iter().map(|row| row.iter().map(|text| [*text]).collect()).collect();
        let mut cells: Vec<(usize, usize, usize, &[&str])> = Vec::new();
        for (i, row) in lines.iter().enumerate() {
            cells.extend(row.iter().enumerate().map(|(j, text)| (i, j, 1, &text[..])));
        }
        table(own.len(), columns, &cells)
    }

    /// spec 070 FR7, spec 003 FR8: what a parameter can be is a number, a range or several of them, and a power of two less one is a number.
    #[test]
    fn ranges_are_read() {
        assert_eq!(ranges("10"), Some(vec![(10, 10)]));
        assert_eq!(ranges("0 to 254"), Some(vec![(0, 254)]));
        assert_eq!(ranges("4–65534"), Some(vec![(4, 65534)]));
        assert_eq!(ranges("4 to 65 534"), Some(vec![(4, 65534)]));
        assert_eq!(ranges("0, or 14 to (2^{32} – 1)"), Some(vec![(0, 0), (14, (1 << 32) - 1)]));
        assert_eq!(ranges("Table A.2"), None);
        assert_eq!(ranges("007"), None);
        assert_eq!([bare("Ssiz^i"), bare("must^a"), bare(" CP_{x}")], ["Ssiz", "must", "CP"]);
    }

    /// spec 070 FR7, spec 003 FR8: a marker has its number, and whether each header has it. A row with a title has neither.
    #[test]
    fn markers_have_their_headers() {
        let head: &[&str] = &["", "S", "C", "main", "part"];
        let end: &[&str] = &["(a note)", "", "", "", ""];
        let of = |own: &[&str]| markers(&rows(5, &[head, &["Those in front", "", "", "", ""], own, end]));
        let found = of(&["", "AB", "0xFF4F", "required", "optional^a"]).unwrap();
        assert_eq!(found, [("AB".to_string(), 0xFF4F, ".required", ".optional")]);
        assert!(of(&["", "AB", "0xff4f", "required", "optional"]).is_err());
        assert!(of(&["", "AB", "0xFF4F", "perhaps", "optional"]).is_err());
    }

    /// spec 070 FR7, spec 003 FR8: words for numbers of passes follow each other, and have as many bits as their range needs.
    #[test]
    fn words_for_passes_follow_each_other() {
        let head: &[&str] = &["N", "Word"];
        let of = |own: &[&[&str]]| passes(&rows(2, &[&[head], own].concat()));
        let found = of(&[&["1", "0"], &["2", "1 0"], &["3 to 6", "11 00 to 11 11"]]).unwrap();
        assert_eq!(found, [(1, 1, "0".into(), 0), (2, 2, "10".into(), 0), (3, 6, "11".into(), 2)]);
        assert!(of(&[&["1", "0"], &["3", "10"]]).is_err());
        assert!(of(&[&["1", "0"], &["2 to 4", "1100 to 1111"]]).is_err());
        assert!(of(&[&["1", "0"], &["2 to 5", "1101 to 1111"]]).is_err());
    }

    /// spec 070 FR7, spec 003 FR8: what neighbors have to be, a state, a number with a sign and one with fifteen decimals are read, and nothing else is.
    #[test]
    fn numbers_and_conditions_are_read() {
        assert_eq!(
            [condition("x^b").unwrap(), condition("≥ 2").unwrap_or((2, 9)), condition("1").unwrap()],
            [(0, 9), (2, 9), (1, 1)]
        );
        assert!(condition("many").is_err());
        assert_eq!(
            [state("a, positive").unwrap(), state("a, negative").unwrap(), state("inside").unwrap()],
            [1, -1, 0]
        );
        assert!(state("a, neither").is_err());
        assert_eq!((integer("–1").unwrap(), signed(-1), signed(1)), (-1, "(-1)".into(), "1".into()));
        assert_eq!(decimals("–1.586 134 342 059 924").unwrap(), -1_586_134_342_059_924);
        assert!(decimals("1.58").is_err());
    }

    /// spec 070 FR7, spec 003 FR8: an equation gives a factor for each component, in whichever order they stand, and refuses what it doesn't know.
    #[test]
    fn factors_of_an_equation() {
        assert_eq!(
            factors("Y_0(x, y) = 0.5 I_0(x, y) + 2 I_1(x, y) – I_2(x, y) (G-9)").unwrap(),
            ["0.5", "2", "-1"]
        );
        assert_eq!(factors("I_1(x, y) = Y_0(x, y) – 0.25 Y_2(x, y) (G-13)").unwrap(), ["1", "", "-0.25"]);
        assert!(factors("I_1(x, y) = Y_0(x, y) – a Y_2(x, y) (G-13)").is_err());
        assert!(factors("no such line").is_err());
    }

    /// spec 070 FR7, spec 003 FR8: each marker that T.801 adds has its number and the headers that can have it, and the last row has only notes.
    #[test]
    fn markers_of_the_extensions_have_their_headers() {
        let head: &[&str] = &["", "S", "C", "main", "part"];
        let end: &[&str] = &["(a note)", "", "", "", ""];
        let of = |own: &[&str]| more_markers(&rows(5, &[&[head], &vec![own; 13][..], &[end]].concat()));
        let found = of(&["what it is", "AB", "0xFF70", "optional", "no"]).unwrap();
        assert_eq!(found[12], ("AB".to_string(), 0xFF70, ".optional", ".notAllowed"));
        assert!(of(&["what it is", "AB", "FF70", "optional", "no"]).is_err());
        assert!(of(&["what it is", "AB", "0xFF70", "required", "no"]).is_err());
        assert!(more_markers(&rows(5, &[head, &["a", "AB", "0xFF70", "no", "no"], end])).is_err());
    }

    /// spec 070 FR7, spec 003 FR8: an illuminant is called by its bytes, or by letters that end with them, and a number that spells another one is refused.
    #[test]
    fn illuminants_are_their_letters() {
        let of = |own: &[&str]| illuminants(&rows(2, &[&["I", "N"], own]));
        assert_eq!(of(&["CIE Illuminant D50", "0x0044 3530"]).unwrap(), ["(\"D50\", 0x00443530)"]);
        assert_eq!(of(&["CIE Illuminant F2", "0x0000 4632"]).unwrap(), ["(\"F2\", 0x00004632)"]);
        assert!(of(&["CIE Illuminant D55", "0x0044 3530"]).is_err());
        assert!(of(&["CIE Illuminant D50", "4535 3000"]).is_err());
    }

    /// spec 070 FR7, spec 003 FR8: of the boxes those are taken that say what an image is. A number has to spell its letters, but for the two that don't
    /// (`docs/spec-issues/jpeg2000-extension-slips.md`).
    #[test]
    fn boxes_of_the_extensions_are_their_letters() {
        let named = |letters: &str| {
            let n = u32::from_be_bytes(letters.as_bytes().try_into().unwrap());
            format!("'{letters}' (0x{:04X} {:04X})", n >> 16, n & 0xFFFF)
        };
        let of = |own: &[String]| {
            let cells: Vec<[&str; 2]> = own.iter().map(|text| ["a box", &**text]).collect();
            let mut all: Vec<&[&str]> = vec![&["Box", "Type"]];
            all.extend(cells.iter().map(|row| &row[..]));
            more_boxes(&[&rows(2, &all)], &[("jp2h".into(), 0x6A70_3268)])
        };
        let mut all: Vec<String> = NEEDED_BOXES.iter().map(|letters| named(letters)).collect();
        all.extend([named("jp2h"), named("free"), "'dxml' (0x786D 6C64)".into()]);
        let found = of(&all).unwrap();
        assert_eq!((found.len(), &found[0]), (9, &("jpch".to_string(), 0x6A70_6368)));
        assert!(of(&[&all[..], &["'fxml' (0x786D 6C64)".into()]].concat()).is_err());
        assert!(of(&all[1..]).is_err());
    }

    /// spec 070 FR7, spec 003 FR8: how far a signal goes on is said for an even end and for an odd one.
    #[test]
    fn extensions_have_both_ends() {
        let head: &[&str] = &["i", "short", "long"];
        assert_eq!(
            extension(&rows(3, &[head, &["odd", "2", "4"], &["even", "1", "3"]])).unwrap(),
            [[1, 3], [2, 4]]
        );
        assert!(extension(&rows(3, &[head, &["even", "1", "3"]])).is_err());
        assert!(extension(&rows(3, &[head, &["odd", "2", "4"], &["both", "1", "3"]])).is_err());
    }
}
